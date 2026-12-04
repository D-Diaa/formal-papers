/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Continuous-Time Flow Subsequence Averages and Sweeping-Out Infrastructure

Foundational infrastructure for continuous-time measure-preserving flows (`AddAction ℝ X` with
`VAddInvariantMeasure ℝ X μ`): upper Lebesgue density of sets and nonnegative functions on
$\mathbb{R}$, flow subsequence averages, universal $L^p$-good and $L^p$-bad sequences,
$\delta$-sweeping out and strong sweeping out, relative upper and lower subsequence densities,
the implication from $\delta$-sweeping out to universal $L^p$-badness, del Junco--Rosenblatt's
Baire-category oscillation upgrade on atomless probability spaces, and nontrivial witnesses.

## Main declarations

- `PaperLib.Dynamics.upperLebesgueDensity`, `PaperLib.Dynamics.funUpperLebesgueDensity`: upper
  Lebesgue density on $\mathbb{R}$ for sets and $\mathbb{R}_{\ge 0}^\infty$-valued functions, with
  monotonicity, unit upper bound, indicator identity, and concrete interval/universe evaluations.
- `PaperLib.Dynamics.flowSubseqAverage`: subsequence averages along `s : ℕ → ℝ` for additive
  actions `[VAdd ℝ X]`, with linearity, constant, shift, 1-based `Finset.Icc 1 N`, and
  measurability lemmas.
- `PaperLib.Dynamics.IsFlowUniversallyGood`, `PaperLib.Dynamics.IsFlowUniversallyBad`,
  `PaperLib.Dynamics.IsDeltaSweepingOut`, `PaperLib.Dynamics.IsStrongSweepingOut`,
  `PaperLib.Dynamics.relUpperDensity`, `PaperLib.Dynamics.relLowerDensity`: universal
  convergence/divergence and sweeping-out predicates over aperiodic probability-preserving flows,
  monotonicity bridges, and relative subsequence densities.
- `PaperLib.Dynamics.not_isFlowUniversallyGood_of_isDeltaSweepingOut`,
  `PaperLib.Dynamics.isFlowUniversallyBad_of_isDeltaSweepingOut`,
  `PaperLib.Dynamics.isDeltaSweepingOut_of_subseq_relLowerDensity`,
  `PaperLib.Dynamics.isFlowUniversallyBad_of_subseq_relLowerDensity`: $\delta$-sweeping out (and
  subsequences with positive relative lower density) implies failure of universal $L^p$-goodness
  (via Fatou's lemma on an explicit irrational 2-torus flow) and full universal $L^p$-badness for
  every $p \in [0, \infty]$.
- `PaperLib.Dynamics.exists_ae_limsup_one_liminf_zero_of_oneSweepingOut`,
  `PaperLib.Dynamics.exists_ae_limsup_one_liminf_zero_of_isStrongSweepingOut`: del
  Junco--Rosenblatt Baire-category oscillation upgrade from $1$-sweeping out to
  $\mu$-almost-everywhere $\limsup = 1$ and $\liminf = 0$.
- `PaperLib.Dynamics.isFlowUniversallyGood_zero`, `PaperLib.Dynamics.not_isDeltaSweepingOut_zero`,
  `PaperLib.Dynamics.not_isStrongSweepingOut_zero`,
  `PaperLib.Dynamics.not_isFlowUniversallyBad_zero`: nontrivial witnesses on the irrational 2-torus
  flow.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology symmDiff

namespace PaperLib.Dynamics

universe u

/-! ### 1. Upper Lebesgue Density on `ℝ` -/

section UpperLebesgueDensity

/-- The upper Lebesgue density of a subset $B \subseteq \mathbb{R}$, defined as
$\overline{d}(B) := \limsup_{J \to \infty} \frac{1}{J}\lambda(B \cap [0, J])$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def upperLebesgueDensity (B : Set ℝ) : ℝ≥0∞ :=
  limsup (fun J : ℝ ↦ volume (B ∩ Icc 0 J) / ENNReal.ofReal J) atTop

lemma upperLebesgueDensity_def (B : Set ℝ) :
    upperLebesgueDensity B =
      limsup (fun J : ℝ ↦ volume (B ∩ Icc 0 J) / ENNReal.ofReal J) atTop := by rfl

/-- The upper Lebesgue density of $\varphi : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$, defined as
$\overline{d}(\varphi) := \limsup_{J \to \infty} \frac{1}{J} \int_{[0, J]} \varphi(t)\,dt$. -/
noncomputable def funUpperLebesgueDensity (φ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun J : ℝ ↦ (∫⁻ t in Icc 0 J, φ t) / ENNReal.ofReal J) atTop

lemma funUpperLebesgueDensity_def (φ : ℝ → ℝ≥0∞) :
    funUpperLebesgueDensity φ =
      limsup (fun J : ℝ ↦ (∫⁻ t in Icc 0 J, φ t) / ENNReal.ofReal J) atTop := by
  rfl

/-- Monotonicity of `upperLebesgueDensity` with respect to set inclusion. -/
theorem upperLebesgueDensity_mono {A B : Set ℝ} (hAB : A ⊆ B) :
    upperLebesgueDensity A ≤ upperLebesgueDensity B :=
  limsup_le_limsup <| Eventually.of_forall fun J ↦
    ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hAB)) _

/-- Monotonicity of `funUpperLebesgueDensity` with respect to pointwise order. -/
theorem funUpperLebesgueDensity_mono {φ ψ : ℝ → ℝ≥0∞} (h : φ ≤ ψ) :
    funUpperLebesgueDensity φ ≤ funUpperLebesgueDensity ψ :=
  limsup_le_limsup <| Eventually.of_forall fun J ↦
    ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_Icc fun t _ ↦ h t) _

/-- The upper Lebesgue density of any subset of $\mathbb{R}$ is at most $1$. -/
theorem upperLebesgueDensity_le_one (B : Set ℝ) : upperLebesgueDensity B ≤ 1 := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with J _
  exact ENNReal.div_le_of_le_mul <| by
    simpa only [one_mul, Real.volume_Icc, sub_zero] using
      measure_mono (μ := volume) (s := B ∩ Icc 0 J) Set.inter_subset_right

/-- For any null-measurable subset $B \subseteq \mathbb{R}$, `upperLebesgueDensity B` coincides
with `funUpperLebesgueDensity (B.indicator 1)`. -/
theorem upperLebesgueDensity_eq_funUpperLebesgueDensity_indicator {B : Set ℝ}
    (hB : NullMeasurableSet B volume) :
    upperLebesgueDensity B = funUpperLebesgueDensity (B.indicator 1) := by
  refine limsup_congr <| Eventually.of_forall fun J ↦ ?_
  have hB' : NullMeasurableSet B (volume.restrict (Icc 0 J)) := hB.mono Measure.restrict_le_self
  rw [lintegral_indicator_one₀ hB', Measure.restrict_apply₀ hB']

/-- Every bounded closed interval `[a, b]` has upper Lebesgue density `0`. -/
theorem upperLebesgueDensity_Icc (a b : ℝ) : upperLebesgueDensity (Icc a b) = 0 := by
  refine Tendsto.limsup_eq <| tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun J : ℝ ↦ volume (Icc a b) / ENNReal.ofReal J) ?_
    (Eventually.of_forall fun _ ↦ bot_le)
    (Eventually.of_forall fun J ↦ ENNReal.div_le_div_right (measure_mono Set.inter_subset_left) _)
  rw [Real.volume_Icc]
  simpa [ENNReal.div_top] using ENNReal.Tendsto.const_div
    (ENNReal.tendsto_ofReal_atTop.comp tendsto_id) (Or.inr ENNReal.ofReal_ne_top)

/-- The whole line `Set.univ : Set ℝ` has upper Lebesgue density `1`. -/
@[simp]
theorem upperLebesgueDensity_univ : upperLebesgueDensity univ = 1 := by
  refine le_antisymm (upperLebesgueDensity_le_one univ) <|
    (Tendsto.limsup_eq <| tendsto_const_nhds.congr' ?_).symm.le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
  rw [univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.div_self (ENNReal.ofReal_pos.mpr hJ).ne' ENNReal.ofReal_ne_top]

/-- The empty set has upper Lebesgue density `0`. -/
@[simp]
theorem upperLebesgueDensity_empty : upperLebesgueDensity ∅ = 0 := by
  simpa using upperLebesgueDensity_Icc 1 0

end UpperLebesgueDensity

/-! ### 2. Flow Subsequence Averages, Universal Predicates, and Relative Density -/

section FlowAveragesAndPredicates

/-- The $N$-th subsequence average $\frac{1}{N} \sum_{k=0}^{N-1} f(s_k +ᵥ x)$ of
$f : X \to \mathbb{R}$ along $s : \mathbb{N} \to \mathbb{R}$ under `[VAdd ℝ X]`. -/
noncomputable def flowSubseqAverage {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f : X → ℝ)
    (N : ℕ) (x : X) : ℝ := (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (s k +ᵥ x)

lemma flowSubseqAverage_def {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f : X → ℝ) (N : ℕ) (x : X) :
    flowSubseqAverage s f N x = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (s k +ᵥ x) := by rfl

@[simp, grind =]
lemma flowSubseqAverage_zero {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f : X → ℝ) (x : X) :
    flowSubseqAverage s f 0 x = 0 := by simp [flowSubseqAverage_def]

lemma flowSubseqAverage_add {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f g : X → ℝ) (N : ℕ) (x : X) :
    flowSubseqAverage s (f + g) N x = flowSubseqAverage s f N x + flowSubseqAverage s g N x := by
  simp [flowSubseqAverage_def, Finset.sum_add_distrib, mul_add]

lemma flowSubseqAverage_sub {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f g : X → ℝ) (N : ℕ) (x : X) :
    flowSubseqAverage s (f - g) N x = flowSubseqAverage s f N x - flowSubseqAverage s g N x := by
  simp [flowSubseqAverage_def, Finset.sum_sub_distrib, mul_sub]

lemma flowSubseqAverage_smul {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (c : ℝ) (f : X → ℝ)
    (N : ℕ) (x : X) : flowSubseqAverage s (c • f) N x = c * flowSubseqAverage s f N x := by
  simp only [flowSubseqAverage_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma flowSubseqAverage_const {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (c : ℝ) {N : ℕ}
    (hN : N ≠ 0) (x : X) : flowSubseqAverage s (fun _ ↦ c) N x = c := by
  rw [flowSubseqAverage_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN) c

/-- 1-based `Finset.Icc 1 N` shift formula for `flowSubseqAverage`. -/
lemma flowSubseqAverage_shift_eq_Icc {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f : X → ℝ)
    (N : ℕ) (x : X) : flowSubseqAverage (fun k ↦ s (k + 1)) f N x =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n +ᵥ x) := by
  rw [flowSubseqAverage_def]; congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- 1-based `Finset.Icc 1 N` reindexing of `flowSubseqAverage s f N x`. -/
lemma flowSubseqAverage_eq_Icc {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (f : X → ℝ) (N : ℕ) (x : X) :
    flowSubseqAverage s f N x = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s (n - 1) +ᵥ x) := by
  simpa using flowSubseqAverage_shift_eq_Icc (fun n ↦ s (n - 1)) f N x

/-- Evaluating a flow subsequence average at `t +ᵥ x` shifts the sampling times by `+ t`. -/
lemma flowSubseqAverage_vadd {X : Type*} [AddAction ℝ X] (s : ℕ → ℝ) (f : X → ℝ) (N : ℕ)
    (t : ℝ) (x : X) :
    flowSubseqAverage s f N (t +ᵥ x) = flowSubseqAverage (fun k ↦ s k + t) f N x := by
  simp only [flowSubseqAverage_def, vadd_vadd]

/-- Measurability of `flowSubseqAverage s f N` when `f` is measurable and `[MeasurableVAdd ℝ X]`. -/
lemma measurable_flowSubseqAverage {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd ℝ X] (s : ℕ → ℝ) {f : X → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (fun x ↦ flowSubseqAverage s f N x) := by
  rw [funext (flowSubseqAverage_def s f N)]
  exact (Finset.measurable_sum _ fun k _ ↦ hf.comp (measurable_const_vadd (s k))).const_mul _

/-- A sequence `s : ℕ → ℝ` is *universally $L^p$-good for flows* if for every aperiodic
probability-preserving $\mathbb{R}$-flow $(X, \mu, +ᵥ)$ in universe `u` and every $f \in L^p(\mu)$,
the flow subsequence averages along $s$ converge $\mu$-almost everywhere to a finite real limit. -/
def IsFlowUniversallyGood (p : ENNReal) (s : ℕ → ℝ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
    μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∀ f : X → ℝ, MemLp f p μ →
      ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s f N x) atTop (nhds L)

lemma isFlowUniversallyGood_def (p : ENNReal) (s : ℕ → ℝ) :
    IsFlowUniversallyGood.{u} p s =
      ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
        [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
        μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∀ f : X → ℝ, MemLp f p μ →
          ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s f N x) atTop (nhds L) := by rfl

lemma isFlowUniversallyGood_iff (p : ENNReal) (s : ℕ → ℝ) :
    IsFlowUniversallyGood.{u} p s ↔
      ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
        [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
        μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∀ f : X → ℝ, MemLp f p μ →
          ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s f N x) atTop (nhds L) := by
  exact Iff.rfl

/-- Monotonicity of `IsFlowUniversallyGood` in $p \le q$. -/
theorem IsFlowUniversallyGood.mono {p q : ENNReal} {s : ℕ → ℝ} (hpq : p ≤ q)
    (h : IsFlowUniversallyGood.{u} p s) : IsFlowUniversallyGood.{u} q s :=
  fun {_} _ _ μ _ _ _ _ haper f hf ↦ h μ haper f (hf.mono_exponent hpq)

/-- A sequence `s : ℕ → ℝ` is *universally $L^p$-bad for flows* if for every aperiodic
probability-preserving $\mathbb{R}$-flow $(X, \mu, +ᵥ)$ in universe `u`, there exists
$f \in L^p(\mu)$ whose flow subsequence averages along $s$ fail to converge $\mu$-almost
everywhere. -/
def IsFlowUniversallyBad (p : ENNReal) (s : ℕ → ℝ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
    μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∃ f : X → ℝ, MemLp f p μ ∧
      ∀ᵐ x ∂μ, ¬ ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s f N x) atTop (nhds L)

lemma isFlowUniversallyBad_def (p : ENNReal) (s : ℕ → ℝ) :
    IsFlowUniversallyBad.{u} p s =
      ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
        [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
        μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∃ f : X → ℝ, MemLp f p μ ∧
          ∀ᵐ x ∂μ, ¬ ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s f N x) atTop (nhds L) := by rfl

lemma isFlowUniversallyBad_iff (p : ENNReal) (s : ℕ → ℝ) :
    IsFlowUniversallyBad.{u} p s ↔
      ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
        [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
        μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∃ f : X → ℝ, MemLp f p μ ∧
          ∀ᵐ x ∂μ, ¬ ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s f N x) atTop (nhds L) := by
  exact Iff.rfl

/-- Antitonicity of `IsFlowUniversallyBad` in $q \le p$: universally $L^p$-bad implies universally
$L^q$-bad. -/
theorem IsFlowUniversallyBad.mono {q p : ENNReal} {s : ℕ → ℝ} (hqp : q ≤ p)
    (h : IsFlowUniversallyBad.{u} p s) : IsFlowUniversallyBad.{u} q s := by
  intro X _ _ μ _ _ _ _ haper; obtain ⟨f, hf, hdiv⟩ := h μ haper
  exact ⟨f, hf.mono_exponent hqp, hdiv⟩

/-- A sequence `s : ℕ → ℝ` is *$\delta$-sweeping out* if for every aperiodic
probability-preserving $\mathbb{R}$-flow $(X, \mu, +ᵥ)$ in universe `u` and every $\varepsilon > 0$,
there exists a measurable set $E \subseteq X$ with $\mu(E) < \varepsilon$ such that
$\limsup_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \mathbf{1}_E(s_k +ᵥ x) \ge \delta$
for $\mu$-almost every $x \in X$. -/
def IsDeltaSweepingOut (δ : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
    μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∀ ε : ℝ, 0 < ε →
      ∃ E : Set X, MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
        ∀ᵐ x ∂μ, δ ≤ limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop

lemma isDeltaSweepingOut_def (δ : ℝ) (s : ℕ → ℝ) :
    IsDeltaSweepingOut.{u} δ s =
      ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
        [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
        μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∀ ε : ℝ, 0 < ε →
          ∃ E : Set X, MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
            ∀ᵐ x ∂μ, δ ≤ limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop := by rfl

lemma isDeltaSweepingOut_iff (δ : ℝ) (s : ℕ → ℝ) :
    IsDeltaSweepingOut.{u} δ s ↔
      ∀ {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
        [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ],
        μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 → ∀ ε : ℝ, 0 < ε →
          ∃ E : Set X, MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
            ∀ᵐ x ∂μ, δ ≤ limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop := by
  exact Iff.rfl

/-- Monotonicity of `IsDeltaSweepingOut` in $\delta_1 \le \delta_2$. -/
theorem IsDeltaSweepingOut.mono {δ₁ δ₂ : ℝ} {s : ℕ → ℝ} (hδ : δ₁ ≤ δ₂)
    (h : IsDeltaSweepingOut.{u} δ₂ s) : IsDeltaSweepingOut.{u} δ₁ s := by
  intro X _ _ μ _ _ _ _ haper ε hε; obtain ⟨E, hEm, hEμ, hlim⟩ := h μ haper ε hε
  exact ⟨E, hEm, hEμ, hlim.mono fun _ hx ↦ hδ.trans hx⟩

/-- A sequence `s : ℕ → ℝ` is *strong sweeping out* if it is $1$-sweeping out. -/
def IsStrongSweepingOut (s : ℕ → ℝ) : Prop := IsDeltaSweepingOut.{u} 1 s

lemma isStrongSweepingOut_def (s : ℕ → ℝ) :
    IsStrongSweepingOut.{u} s = IsDeltaSweepingOut.{u} 1 s := by rfl

lemma isStrongSweepingOut_iff (s : ℕ → ℝ) :
    IsStrongSweepingOut.{u} s ↔ IsDeltaSweepingOut.{u} 1 s := by exact Iff.rfl

/-- The relative upper density of $B$ along a sequence $a : \mathbb{N} \to \alpha$, defined as
$\limsup_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \mathbf{1}_B(a_k)$. -/
noncomputable def relUpperDensity {α : Type*} (a : ℕ → α) (B : Set α) : ℝ :=
  limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator 1 (a k)) atTop

lemma relUpperDensity_def {α : Type*} (a : ℕ → α) (B : Set α) :
    relUpperDensity a B =
      limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator 1 (a k)) atTop := by rfl

/-- The relative lower density of $B$ along a sequence $a : \mathbb{N} \to \alpha$, defined as
$\liminf_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \mathbf{1}_B(a_k)$. -/
noncomputable def relLowerDensity {α : Type*} (a : ℕ → α) (B : Set α) : ℝ :=
  liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator 1 (a k)) atTop

lemma relLowerDensity_def {α : Type*} (a : ℕ → α) (B : Set α) :
    relLowerDensity a B =
      liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator 1 (a k)) atTop := by rfl

private lemma indicator_avg_bounds {α : Type*} (a : ℕ → α) (B : Set α) (N : ℕ) :
    0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator (1 : α → ℝ) (a k) ∧
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator (1 : α → ℝ) (a k) ≤ 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), ?_⟩
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hsum : ∑ k ∈ Finset.range N, B.indicator (1 : α → ℝ) (a k) ≤ (N : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ show B.indicator (1 : α → ℝ) (a k) ≤ 1 from
      Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (a k)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel₀ hpos.ne')

private lemma indicator_avg_bdd {α : Type*} (a : ℕ → α) (B : Set α) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator 1 (a k)) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B.indicator 1 (a k)) :=
  ⟨⟨1, eventually_map.mpr (Eventually.of_forall fun N ↦ (indicator_avg_bounds a B N).2)⟩,
   ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦ (indicator_avg_bounds a B N).1)⟩⟩

/-- Relative lower density is nonnegative. -/
theorem relLowerDensity_nonneg {α : Type*} (a : ℕ → α) (B : Set α) : 0 ≤ relLowerDensity a B :=
  le_liminf_of_le (indicator_avg_bdd a B).1.isCoboundedUnder_ge
    (Eventually.of_forall fun N ↦ (indicator_avg_bounds a B N).1)

/-- Relative lower density is bounded above by relative upper density. -/
theorem relLowerDensity_le_relUpperDensity {α : Type*} (a : ℕ → α) (B : Set α) :
    relLowerDensity a B ≤ relUpperDensity a B :=
  liminf_le_limsup (indicator_avg_bdd a B).1 (indicator_avg_bdd a B).2

/-- Relative upper density is at most `1`. -/
theorem relUpperDensity_le_one {α : Type*} (a : ℕ → α) (B : Set α) : relUpperDensity a B ≤ 1 :=
  limsup_le_of_le (indicator_avg_bdd a B).2.isCoboundedUnder_le
    (Eventually.of_forall fun N ↦ (indicator_avg_bounds a B N).2)

/-- Monotonicity of `relUpperDensity` in $B_1 \subseteq B_2$. -/
theorem relUpperDensity_mono {α : Type*} (a : ℕ → α) {B₁ B₂ : Set α} (h : B₁ ⊆ B₂) :
    relUpperDensity a B₁ ≤ relUpperDensity a B₂ :=
  limsup_le_limsup (Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦
        Set.indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) (a k))
      (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (indicator_avg_bdd a B₁).2.isCoboundedUnder_le (indicator_avg_bdd a B₂).1

/-- Monotonicity of `relLowerDensity` in $B_1 \subseteq B_2$. -/
theorem relLowerDensity_mono {α : Type*} (a : ℕ → α) {B₁ B₂ : Set α} (h : B₁ ⊆ B₂) :
    relLowerDensity a B₁ ≤ relLowerDensity a B₂ :=
  liminf_le_liminf (Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦
        Set.indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) (a k))
      (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (indicator_avg_bdd a B₁).2 (indicator_avg_bdd a B₂).1.isCoboundedUnder_ge

/-- Cardinality-ratio formulation of `relUpperDensity`. -/
lemma relUpperDensity_eq_card_div {α : Type*} (a : ℕ → α) (B : Set α) [DecidablePred (· ∈ B)] :
    relUpperDensity a B =
      limsup (fun N : ℕ ↦ (((Finset.range N).filter (fun k ↦ a k ∈ B)).card : ℝ) / N) atTop := by
  rw [relUpperDensity_def]; congr 1; ext N; simp [Set.indicator, div_eq_inv_mul]

/-- Cardinality-ratio formulation of `relLowerDensity`. -/
lemma relLowerDensity_eq_card_div {α : Type*} (a : ℕ → α) (B : Set α) [DecidablePred (· ∈ B)] :
    relLowerDensity a B =
      liminf (fun N : ℕ ↦ (((Finset.range N).filter (fun k ↦ a k ∈ B)).card : ℝ) / N) atTop := by
  rw [relLowerDensity_def]; congr 1; ext N; simp [Set.indicator, div_eq_inv_mul]

end FlowAveragesAndPredicates

/-! ### 3. Irrational Two-Torus Witness and Remark (a) -/

section IrrationalTorusAndRemarkA

private structure IrrationalTorus : Type u where
  toProd : ULift.{u} (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

private def irrationalTorusEquiv : IrrationalTorus.{u} ≃ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  ⟨fun x ↦ x.toProd.down, fun p ↦ ⟨⟨p⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : MeasurableSpace IrrationalTorus.{u} :=
  MeasurableSpace.comap irrationalTorusEquiv inferInstance

private def irrationalTorusMeasEquiv :
    IrrationalTorus.{u} ≃ᵐ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  ⟨irrationalTorusEquiv, measurable_iff_comap_le.mpr le_rfl,
    fun _ ⟨t, ht, h⟩ ↦ h ▸ by simpa [Set.preimage_preimage] using ht⟩

private noncomputable def irrationalTorusMeasure : Measure IrrationalTorus.{u} :=
  Measure.map irrationalTorusMeasEquiv.symm
    ((volume : Measure (AddCircle (1 : ℝ))).prod (volume : Measure (AddCircle (1 : ℝ))))

private instance : IsProbabilityMeasure irrationalTorusMeasure.{u} := ⟨by
  rw [irrationalTorusMeasure, Measure.map_apply irrationalTorusMeasEquiv.symm.measurable .univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ,
    ENNReal.ofReal_one, one_mul]⟩

private instance : MeasurableSpace.CountablySeparated IrrationalTorus.{u} := by
  have : MeasurableSpace.CountablyGenerated IrrationalTorus.{u} := .comap _
  have : MeasurableSingletonClass IrrationalTorus.{u} :=
    ⟨fun x ↦ ⟨{irrationalTorusEquiv x}, measurableSet_singleton _, by
      ext y; simp [irrationalTorusEquiv.injective.eq_iff]⟩⟩
  infer_instance

private noncomputable instance : AddAction ℝ IrrationalTorus.{u} where
  vadd t x := irrationalTorusEquiv.symm
    (x.toProd.down.1 + (t : AddCircle (1 : ℝ)),
      x.toProd.down.2 + (Real.sqrt 2 * t : AddCircle (1 : ℝ)))
  zero_vadd x := irrationalTorusEquiv.injective <| by
    change (x.toProd.down.1 + (0 : ℝ), x.toProd.down.2 + (Real.sqrt 2 * 0 : ℝ)) = x.toProd.down
    simp
  add_vadd s t x := irrationalTorusEquiv.injective <| by
    change (x.toProd.down.1 + ((s + t : ℝ) : AddCircle (1 : ℝ)),
      x.toProd.down.2 + ((Real.sqrt 2 * (s + t) : ℝ) : AddCircle (1 : ℝ))) =
      (x.toProd.down.1 + (t : AddCircle (1 : ℝ)) + (s : AddCircle (1 : ℝ)),
        x.toProd.down.2 + (Real.sqrt 2 * t : AddCircle (1 : ℝ)) +
          (Real.sqrt 2 * s : AddCircle (1 : ℝ)))
    ext <;> simp [QuotientAddGroup.mk_add, mul_add] <;> abel

private instance : MeasurableVAdd₂ ℝ IrrationalTorus.{u} where
  measurable_vadd := irrationalTorusMeasEquiv.symm.measurable.comp <| Measurable.prodMk
    (((irrationalTorusMeasEquiv.measurable.comp measurable_snd).fst).add
      (QuotientAddGroup.continuous_mk.measurable.comp measurable_fst))
    (((irrationalTorusMeasEquiv.measurable.comp measurable_snd).snd).add
      (QuotientAddGroup.continuous_mk.measurable.comp (measurable_const.mul measurable_fst)))

private lemma irrationalTorus_vaddInvariant :
    VAddInvariantMeasure ℝ IrrationalTorus.{u} irrationalTorusMeasure.{u} := ⟨fun c s hs ↦ by
  have hmp := (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
      (c : AddCircle (1 : ℝ))).prod
    (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
      (Real.sqrt 2 * c : AddCircle (1 : ℝ)))
  rw [irrationalTorusMeasure, Measure.map_apply irrationalTorusMeasEquiv.symm.measurable
      (measurable_const_vadd c hs), Measure.map_apply irrationalTorusMeasEquiv.symm.measurable hs]
  exact hmp.measure_preimage (irrationalTorusMeasEquiv.symm.measurable hs).nullMeasurableSet⟩

private lemma irrationalTorus_aperiodic :
    irrationalTorusMeasure.{u}
      {x : IrrationalTorus.{u} | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 := by
  have hempty : {x : IrrationalTorus.{u} | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro a b hab heq; have hpair := congrArg irrationalTorusEquiv heq
    have h1 : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact add_left_cancel (congrArg Prod.fst hpair)
    have h2 : ((Real.sqrt 2 * (a - b) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [mul_sub, QuotientAddGroup.mk_sub, sub_eq_zero]
      exact add_left_cancel (congrArg Prod.snd hpair)
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
    rw [zsmul_one] at hm hn
    have hm0 : (m : ℝ) ≠ 0 := fun h0 ↦ hab (sub_eq_zero.mp (by linarith))
    exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), by
      push_cast; symm; rw [eq_div_iff hm0]; rw [← hm] at hn; linarith⟩
  rw [hempty, measure_empty]

private lemma vadd_measurePreserving {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [AddAction ℝ X] [MeasurableVAdd ℝ X] [VAddInvariantMeasure ℝ X μ] (t : ℝ) :
    MeasurePreserving (fun x : X ↦ t +ᵥ x) μ μ :=
  ⟨measurable_const_vadd t, Measure.ext fun A hA ↦ by
    rw [Measure.map_apply (measurable_const_vadd t) hA]
    exact VAddInvariantMeasure.measure_preimage_vadd t hA⟩

private lemma flowSubseqAverage_abs_le {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) {f : X → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hB0 : 0 ≤ B) (N : ℕ) (x : X) : |flowSubseqAverage s f N x| ≤ B := by
  rcases eq_or_ne N 0 with rfl | hN; · simpa using hB0
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [flowSubseqAverage_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hsum : |∑ k ∈ Finset.range N, f (s k +ᵥ x)| ≤ (N : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hB (s k +ᵥ x)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel_left₀ hpos.ne' B)

private lemma lintegral_ofReal_flowSubseqAverage_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddAction ℝ X] [MeasurableVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    (s : ℕ → ℝ) {E : Set X} (hE : MeasurableSet E) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ x, ENNReal.ofReal (flowSubseqAverage s (E.indicator 1) N x) ∂μ = μ E := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_eq : ∀ x, ENNReal.ofReal (flowSubseqAverage s (E.indicator 1) N x) =
      (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, E.indicator (1 : X → ℝ≥0∞) (s k +ᵥ x) := fun x ↦ by
    rw [flowSubseqAverage_def, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]; congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun k ↦ E.indicator (1 : X → ℝ) (s k +ᵥ x))
      fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : s k +ᵥ x ∈ E <;> simp [hk]
  simp_rw [hsum_eq]
  have hm : ∀ k, Measurable (fun x : X ↦ E.indicator (1 : X → ℝ≥0∞) (s k +ᵥ x)) :=
    fun k ↦ (measurable_one.indicator hE).comp (measurable_const_vadd (s k))
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hm k),
    lintegral_finsetSum _ fun k _ ↦ hm k]
  have hterm : ∀ k ∈ Finset.range N,
      ∫⁻ x, E.indicator (1 : X → ℝ≥0∞) (s k +ᵥ x) ∂μ = μ E := fun k _ ↦ by
    have hcomp : (fun x ↦ E.indicator (1 : X → ℝ≥0∞) (s k +ᵥ x)) =
        ((fun x ↦ s k +ᵥ x) ⁻¹' E).indicator 1 := by
      ext x; by_cases hk : s k +ᵥ x ∈ E <;> simp [Set.indicator, hk]
    rw [hcomp, lintegral_indicator_one₀ ((measurable_const_vadd (s k) hE).nullMeasurableSet),
      VAddInvariantMeasure.measure_preimage_vadd (s k) hE]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N), one_mul]

private lemma fatou_liminf_flowSubseqAverage_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddAction ℝ X] [MeasurableVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    (s : ℕ → ℝ) {E : Set X} (hEm : MeasurableSet E) :
    ∫⁻ x, ENNReal.ofReal (liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop) ∂μ ≤
      μ E := by
  have hfat := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ))
    (f := fun N x ↦ ENNReal.ofReal (flowSubseqAverage s (E.indicator 1) N x))
    fun N ↦ (measurable_flowSubseqAverage s (measurable_const.indicator hEm) N).ennreal_ofReal
  have hcongr :
      ∫⁻ x, ENNReal.ofReal (liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop) ∂μ =
      ∫⁻ x, liminf (fun N : ℕ ↦ ENNReal.ofReal (flowSubseqAverage s (E.indicator 1) N x)) atTop
        ∂μ := lintegral_congr fun x ↦ by
    have hb := indicator_avg_bdd (fun k ↦ s k +ᵥ x) E
    exact Monotone.map_liminf_of_continuousAt (F := atTop) (f := ENNReal.ofReal)
      (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab) _ ENNReal.continuous_ofReal.continuousAt
      hb.1.isCoboundedUnder_ge hb.2
  have hrhs : liminf (fun N ↦ ∫⁻ x, ENNReal.ofReal (flowSubseqAverage s (E.indicator 1) N x) ∂μ)
      atTop = μ E :=
    Tendsto.liminf_eq (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦
      (lintegral_ofReal_flowSubseqAverage_indicator s hEm hN).symm))
  exact hcongr ▸ hfat.trans_eq hrhs

/-- If `s : ℕ → ℝ` is $\delta$-sweeping out for some $\delta > 0$, then `s` is not universally
$L^p$-good for flows for any $p \in [0, \infty]$ (proved via Fatou's lemma on the irrational
two-torus flow). -/
theorem not_isFlowUniversallyGood_of_isDeltaSweepingOut {δ : ℝ} (hδ : 0 < δ) {s : ℕ → ℝ}
    (hs : IsDeltaSweepingOut.{u} δ s) (p : ENNReal) : ¬ IsFlowUniversallyGood.{u} p s := by
  intro hgood
  have : VAddInvariantMeasure ℝ IrrationalTorus.{u} irrationalTorusMeasure.{u} :=
    irrationalTorus_vaddInvariant
  obtain ⟨E, hEm, hEμ, hlimsup⟩ := hs irrationalTorusMeasure.{u} irrationalTorus_aperiodic
    (δ / 2) (half_pos hδ)
  have hf_mem : MemLp (E.indicator (1 : IrrationalTorus.{u} → ℝ)) p irrationalTorusMeasure.{u} :=
    MemLp.of_bound ((measurable_const.indicator hEm).aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; by_cases hx : x ∈ E <;> simp [hx])
  have hae := hgood irrationalTorusMeasure.{u} irrationalTorus_aperiodic (E.indicator 1) hf_mem
  have hliminf : ∀ᵐ x ∂irrationalTorusMeasure.{u},
      δ ≤ liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop := by
    filter_upwards [hlimsup, hae] with x hx1 ⟨L, hL⟩; rwa [hL.liminf_eq, ← hL.limsup_eq]
  have hdelta_le : ENNReal.ofReal δ ≤ irrationalTorusMeasure.{u} E :=
    (by simp : ENNReal.ofReal δ = ∫⁻ _ : IrrationalTorus.{u}, ENNReal.ofReal δ
      ∂irrationalTorusMeasure.{u}).trans_le <|
      (lintegral_mono_ae (hliminf.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)).trans
        (fatou_liminf_flowSubseqAverage_indicator s hEm)
  linarith [(ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).mp (lt_of_le_of_lt hdelta_le hEμ)]

private noncomputable def flowAvgOsc {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (g : X → ℝ) (x : X) : ℝ :=
  limsup (fun N ↦ flowSubseqAverage s g N x) atTop -
    liminf (fun N ↦ flowSubseqAverage s g N x) atTop

private lemma measurable_flowAvgOsc {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd ℝ X] (s : ℕ → ℝ) {g : X → ℝ} (hg : Measurable g) :
    Measurable (flowAvgOsc s g) :=
  (Measurable.limsup fun N ↦ measurable_flowSubseqAverage s hg N).sub
    (Measurable.liminf fun N ↦ measurable_flowSubseqAverage s hg N)

private lemma flowAvgOsc_bdd {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) {g : X → ℝ} {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) (hB0 : 0 ≤ B) (x : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ flowSubseqAverage s g N x) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun N ↦ flowSubseqAverage s g N x) :=
  ⟨⟨B, eventually_map.mpr (Eventually.of_forall fun N ↦
      (le_abs_self _).trans (flowSubseqAverage_abs_le s hB hB0 N x))⟩,
   ⟨-B, eventually_map.mpr (Eventually.of_forall fun N ↦
      neg_le_of_abs_le (flowSubseqAverage_abs_le s hB hB0 N x))⟩⟩

private lemma flowAvgOsc_nonneg_of_bounded {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) {g : X → ℝ}
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hB0 : 0 ≤ B) (x : X) : 0 ≤ flowAvgOsc s g x :=
  sub_nonneg.mpr (liminf_le_limsup (flowAvgOsc_bdd s hB hB0 x).1 (flowAvgOsc_bdd s hB hB0 x).2)

private lemma not_converges_of_flowAvgOsc_pos {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) (g : X → ℝ)
    {x : X} (hpos : 0 < flowAvgOsc s g x) :
    ¬ ∃ L : ℝ, Tendsto (fun N ↦ flowSubseqAverage s g N x) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h0 : flowAvgOsc s g x = 0 := by simp [flowAvgOsc, hL.limsup_eq, hL.liminf_eq]
  linarith

private lemma limsup_liminf_flowAvg_perturbation {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ)
    {u v : X → ℝ} {Bu Bv L η : ℝ} (hu : ∀ y, |u y| ≤ Bu) (hu0 : 0 ≤ Bu)
    (hv : ∀ y, |v y| ≤ Bv) (hv0 : 0 ≤ Bv) {x : X}
    (h_ev : ∀ᶠ N in atTop, L - η ≤ flowSubseqAverage s u N x ∧ flowSubseqAverage s u N x ≤ L + η) :
    (L - η) + limsup (fun N ↦ flowSubseqAverage s v N x) atTop ≤
      limsup (fun N ↦ flowSubseqAverage s (u + v) N x) atTop ∧
    liminf (fun N ↦ flowSubseqAverage s (u + v) N x) atTop ≤
      (L + η) + liminf (fun N ↦ flowSubseqAverage s v N x) atTop := by
  have ⟨hsup_v, hinf_v⟩ := flowAvgOsc_bdd s hv hv0 x
  have huv : ∀ y, |(u + v) y| ≤ Bu + Bv := fun y ↦ (abs_add_le _ _).trans (add_le_add (hu y) (hv y))
  have ⟨hsup_uv, hinf_uv⟩ := flowAvgOsc_bdd s huv (add_nonneg hu0 hv0) x
  have hbl : IsBoundedUnder (· ≥ ·) atTop (fun N ↦ (L - η) + flowSubseqAverage s v N x) :=
    ⟨L - η - Bv, eventually_map.mpr (Eventually.of_forall fun N ↦
      by linarith [neg_le_of_abs_le (flowSubseqAverage_abs_le s hv hv0 N x)])⟩
  have hbu : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ (L + η) + flowSubseqAverage s v N x) :=
    ⟨L + η + Bv, eventually_map.mpr (Eventually.of_forall fun N ↦
      by linarith [(le_abs_self _).trans (flowSubseqAverage_abs_le s hv hv0 N x)])⟩
  refine ⟨?_, ?_⟩
  · simpa only [limsup_const_add _ _ _ hsup_v hinf_v.isCoboundedUnder_le] using
      limsup_le_limsup (h_ev.mono fun N hN ↦ by rw [flowSubseqAverage_add]; linarith [hN.1])
        hbl.isCoboundedUnder_le hsup_uv
  · simpa only [liminf_const_add _ _ _ hsup_v.isCoboundedUnder_ge hinf_v] using
      liminf_le_liminf (h_ev.mono fun N hN ↦ by rw [flowSubseqAverage_add]; linarith [hN.2])
        hinf_uv hbu.isCoboundedUnder_ge

private lemma flowAvgOsc_add_ge_of_bounded {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) {g h : X → ℝ}
    {B r : ℝ} (hg : ∀ x, |g x| ≤ B) (hg0 : 0 ≤ B) (hh : ∀ x, |h x| ≤ r) (hr0 : 0 ≤ r) (x : X) :
    flowAvgOsc s g x - 2 * r ≤ flowAvgOsc s (g + h) x := by
  have hp := limsup_liminf_flowAvg_perturbation s (L := 0) (η := r) hh hr0 hg hg0 (x := x)
    (Eventually.of_forall fun N ↦ by
      have hbd := abs_le.mp (flowSubseqAverage_abs_le s hh hr0 N x)
      exact ⟨by linarith, by linarith⟩)
  rw [add_comm g h]; dsimp only [flowAvgOsc] at hp ⊢; linarith [hp.1, hp.2]

private lemma flowAvgOsc_add_ge_of_zero {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ) {g h : X → ℝ}
    {B r : ℝ} (hg : ∀ x, |g x| ≤ B) (hg0 : 0 ≤ B) (hh : ∀ x, |h x| ≤ r) (hr0 : 0 ≤ r) {x : X}
    (h0 : flowAvgOsc s g x = 0) : flowAvgOsc s h x ≤ flowAvgOsc s (g + h) x := by
  have ⟨hsup_g, hinf_g⟩ := flowAvgOsc_bdd s hg hg0 x
  set L := limsup (fun N ↦ flowSubseqAverage s g N x) atTop
  have htend : Tendsto (fun N ↦ flowSubseqAverage s g N x) atTop (nhds L) :=
    tendsto_of_liminf_eq_limsup (by dsimp [flowAvgOsc] at h0; linarith) rfl hsup_g hinf_g
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hp := limsup_liminf_flowAvg_perturbation s hg hg0 hh hr0
    (htend.eventually (Icc_mem_nhds
      (sub_lt_self L (half_pos hε)) (lt_add_of_pos_right L (half_pos hε))))
  dsimp only [flowAvgOsc]; linarith [hp.1, hp.2]

private lemma exists_small_osc_band {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [AddAction ℝ X] [MeasurableVAdd ℝ X] (s : ℕ → ℝ) {g : X → ℝ}
    (hg : Measurable g) (k : ℕ) :
    ∃ η : ℝ, 0 < η ∧ μ {x : X | 0 < flowAvgOsc s g x ∧ flowAvgOsc s g x < η} <
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2)) := by
  let A : ℕ → Set X := fun m ↦
    {x : X | 0 < flowAvgOsc s g x ∧ flowAvgOsc s g x < ((m : ℝ) + 1)⁻¹}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    (measurableSet_lt measurable_const (measurable_flowAvgOsc s hg)).inter
      (measurableSet_lt (measurable_flowAvgOsc s hg) measurable_const)
  have hA_anti : Antitone A := fun m n hmn x hx ↦
    ⟨hx.1, hx.2.trans_le (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩
  have hA_iInter : (⋂ m : ℕ, A m) = ∅ := by
    ext x; simp only [Set.mem_iInter, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (h 0).1
    exact (h m).2.not_ge (by simpa [one_div] using hm.le)
  have htend : Tendsto (fun m ↦ μ (A m)) atTop (nhds 0) := by
    simpa [Function.comp_def, hA_iInter] using tendsto_measure_iInter_atTop
      (fun m ↦ (hA_meas m).nullMeasurableSet) hA_anti ⟨0, measure_ne_top μ _⟩
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity :
    (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2))))).exists
  exact ⟨((m : ℝ) + 1)⁻¹, by positivity, hm⟩

private lemma measure_liminf_indicator_ge_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [AddAction ℝ X] [MeasurableVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
    {δ : ℝ} (hδ : 0 < δ) (s : ℕ → ℝ) {E : Set X} (hEm : MeasurableSet E)
    {ε : ℝ} (hEμ : μ E < ENNReal.ofReal (δ * ε)) :
    μ {x : X | δ / 2 ≤ liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop} <
      ENNReal.ofReal (2 * ε) := by
  let B : Set X := {x : X | δ / 2 ≤ liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop}
  let φ : X → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop)
  have hφm : Measurable φ := (Measurable.liminf fun N ↦
    measurable_flowSubseqAverage s (measurable_const.indicator hEm) N).ennreal_ofReal
  have hmarkov : ENNReal.ofReal (δ / 2) * μ B ≤ μ E :=
    (mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx) bot_le).trans
      ((mul_meas_ge_le_lintegral₀ hφm.aemeasurable _).trans
        (fatou_liminf_flowSubseqAverage_indicator s hEm))
  refine (ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [mul_comm (μ B), mul_comm _ (ENNReal.ofReal (δ / 2))]
  exact hmarkov.trans_lt
    (hEμ.trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring))

private lemma flowAvgOsc_smul_indicator_ge {X : Type*} [VAdd ℝ X] (s : ℕ → ℝ)
    {c δ : ℝ} (hc : 0 < c) {E : Set X} {x : X}
    (hsup : δ ≤ limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop)
    (hinf : liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop < δ / 2) :
    c * δ / 2 < flowAvgOsc s (c • E.indicator 1) x := by
  have hb := indicator_avg_bdd (fun k ↦ s k +ᵥ x) E
  have hsup_eq : limsup (fun N ↦ flowSubseqAverage s (c • E.indicator 1) N x) atTop =
      c * limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop := by
    simp_rw [flowSubseqAverage_smul]
    exact (Monotone.map_limsup_of_continuousAt (F := atTop) (f := (c * ·))
      (fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc.le) _ (by fun_prop)
      hb.1 hb.2.isCoboundedUnder_le).symm
  have hinf_eq : liminf (fun N ↦ flowSubseqAverage s (c • E.indicator 1) N x) atTop =
      c * liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop := by
    simp_rw [flowSubseqAverage_smul]
    exact (Monotone.map_liminf_of_continuousAt (F := atTop) (f := (c * ·))
      (fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc.le) _ (by fun_prop)
      hb.1.isCoboundedUnder_ge hb.2).symm
  dsimp only [flowAvgOsc]; rw [hsup_eq, hinf_eq]; nlinarith

private structure RemarkAStep {X : Type*} [MeasurableSpace X] [VAdd ℝ X] (μ : Measure X)
    (δ : ℝ) (s : ℕ → ℝ) (k : ℕ) (g : X → ℝ) (r : ℝ) where
  c : ℝ
  rNext : ℝ
  E : Set X
  η : ℝ
  hc : 0 < c
  hrNext : 0 < rNext
  hsum : c + rNext ≤ r
  hr_half : rNext ≤ r / 2
  hEm : MeasurableSet E
  hEμ : μ E < ENNReal.ofReal (δ * (2 : ℝ)⁻¹ ^ (k + 3))
  hlim : ∀ᵐ x ∂μ, δ ≤ limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop
  hη_gt : 2 * rNext < η
  hc_gt : 2 * rNext ≤ c * δ / 4
  hη_meas : μ {x : X | 0 < flowAvgOsc s (g + c • E.indicator 1) x ∧
      flowAvgOsc s (g + c • E.indicator 1) x < η} < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2))

private noncomputable def chooseRemarkAStep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [AddAction ℝ X] [MeasurableVAdd ℝ X] {δ : ℝ} (hδ : 0 < δ) {s : ℕ → ℝ}
    (hsweep : ∀ ε : ℝ, 0 < ε → ∃ E : Set X, MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
      ∀ᵐ x ∂μ, δ ≤ limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop)
    (k : ℕ) {g : X → ℝ} (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    RemarkAStep μ δ s k g r := by
  let c : ℝ := r / 2
  have hc : 0 < c := half_pos hr
  have h1 := hsweep (δ * (2 : ℝ)⁻¹ ^ (k + 3)) (by positivity)
  let E : Set X := Classical.choose h1
  have hE := Classical.choose_spec h1
  have h2 := exists_small_osc_band μ s
    (hg.add ((measurable_one.indicator hE.1).const_smul c)) k
  let η : ℝ := Classical.choose h2
  have hη := Classical.choose_spec h2
  let r' : ℝ := min (r / 2) (min (η / 4) (c * δ / 8))
  have hη_pos : 0 < η := hη.1
  have hr'_pos : 0 < r' := lt_min (half_pos hr) (lt_min (by positivity) (by positivity))
  have hr'_le_half : r' ≤ r / 2 := min_le_left _ _
  have hr'_le_eta : r' ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr'_le_c : r' ≤ c * δ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨c, r', E, η, hc, hr'_pos, by dsimp [c]; linarith, hr'_le_half, hE.1, hE.2.1, hE.2.2,
    by linarith, by linarith, hη.2⟩

/-- Every $\delta$-sweeping out sequence ($\delta > 0$) is universally $L^p$-bad for flows for
every $p \in [0, \infty]$. -/
theorem isFlowUniversallyBad_of_isDeltaSweepingOut {δ : ℝ} (hδ : 0 < δ) {s : ℕ → ℝ}
    (hs : IsDeltaSweepingOut.{u} δ s) (p : ENNReal) : IsFlowUniversallyBad.{u} p s := by
  intro X _ _ μ _ _ _ _ haper
  have hsweep := hs μ haper
  let Inv (k : ℕ) := {p : (X → ℝ) × ℝ //
    Measurable p.1 ∧ 0 < p.2 ∧ p.2 ≤ (2 : ℝ)⁻¹ ^ k ∧ ∀ x, 0 ≤ p.1 x ∧ p.1 x + p.2 ≤ 1}
  let step : ∀ k, Inv k → Inv (k + 1) := fun k ⟨⟨g, r⟩, hg, hr, hr_pow, hbd⟩ ↦
    let d := chooseRemarkAStep hδ hsweep k hg hr
    ⟨(g + d.c • d.E.indicator 1, d.rNext),
      hg.add ((measurable_const.indicator d.hEm).const_smul d.c), d.hrNext,
      d.hr_half.trans (by
        rw [pow_succ, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_right hr_pow (by norm_num)),
      fun x ↦ by
        have hE0 : 0 ≤ d.E.indicator (1 : X → ℝ) x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        have hE1 : d.E.indicator (1 : X → ℝ) x ≤ 1 :=
          Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x
        refine ⟨add_nonneg (hbd x).1 (mul_nonneg d.hc.le hE0), ?_⟩
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [(hbd x).2, d.hc, d.hsum]⟩
  let seq : ∀ k, Inv k := fun k ↦ Nat.rec ⟨(0, 1), measurable_zero, zero_lt_one, by norm_num,
    fun _ ↦ ⟨le_rfl, by norm_num⟩⟩ step k
  let g : ℕ → X → ℝ := fun k ↦ (seq k).1.1
  let r : ℕ → ℝ := fun k ↦ (seq k).1.2
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (seq k).2.1
  have hr_pos : ∀ k, 0 < r k := fun k ↦ (seq k).2.2.1
  have hg_bd : ∀ k x, 0 ≤ g k x ∧ g k x + r k ≤ 1 := fun k x ↦ (seq k).2.2.2.2 x
  let d : ∀ k, RemarkAStep μ δ s k (g k) (r k) :=
    fun k ↦ chooseRemarkAStep hδ hsweep k (hg_meas k) (hr_pos k)
  have hr_eq : ∀ k, r (k + 1) = (d k).rNext := fun _ ↦ rfl
  have hg_eq : ∀ k, g (k + 1) = g k + (d k).c • (d k).E.indicator 1 := fun _ ↦ rfl
  have hg_mono : ∀ m n x, m ≤ n → g m x ≤ g n x ∧ g n x + r n ≤ g m x + r m := by
    intro m n x hmn; induction n, hmn using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ n _ ih =>
      have hE0 : 0 ≤ (d n).E.indicator (1 : X → ℝ) x :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hE1 : (d n).E.indicator (1 : X → ℝ) x ≤ 1 :=
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x
      have hgn1 : g (n + 1) x = g n x + (d n).c * (d n).E.indicator 1 x := by rw [hg_eq n]; rfl
      have hrn1 : r (n + 1) = (d n).rNext := hr_eq n
      exact ⟨ih.1.trans (by nlinarith [(d n).hc]),
        by nlinarith [(d n).hc, hE0, hE1, (d n).hsum, ih.2]⟩
  let f : X → ℝ := fun x ↦ ⨆ k : ℕ, g k x
  have hf_bd : ∀ k x, g k x ≤ f x ∧ f x ≤ g k x + r k := fun k x ↦ by
    have hbdd : BddAbove (Set.range fun n ↦ g n x) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; linarith [(hg_bd n x).2, hr_pos n]⟩
    refine ⟨le_ciSup hbdd k, ciSup_le fun n ↦ ?_⟩
    rcases le_total k n with hkn | hnk
    · linarith [(hg_mono k n x hkn).2, hr_pos n]
    · linarith [(hg_mono n k x hnk).1, hr_pos k]
  have hf_mem : MemLp f p μ := MemLp.of_bound (Measurable.iSup hg_meas).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr
        ⟨by linarith [(hg_bd 0 x).1, (hf_bd 0 x).1], by linarith [(hg_bd 0 x).2, (hf_bd 0 x).2]⟩)
  let B : ℕ → Set X := fun k ↦
    {x : X | δ / 2 ≤ liminf (fun N ↦ flowSubseqAverage s ((d k).E.indicator 1) N x) atTop}
  let D : ℕ → Set X := fun k ↦
    {x : X | 0 < flowAvgOsc s (g (k + 1)) x ∧ flowAvgOsc s (g (k + 1)) x < (d k).η}
  have htsum : ∑' k : ℕ, μ (B k ∪ D k) ≠ ∞ := by
    have hle : (fun k : ℕ ↦ μ (B k ∪ D k)) ≤ fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) :=
      fun k ↦ by
        have hB_lt : μ (B k) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2)) :=
          (measure_liminf_indicator_ge_lt hδ s (d k).hEm (ε := (2 : ℝ)⁻¹ ^ (k + 3))
            (by simpa [pow_succ, mul_assoc] using (d k).hEμ)).trans_eq (by congr 1; ring)
        have hD_lt : μ (D k) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 2)) := by
          simpa only [D, hg_eq k] using (d k).hη_meas
        refine (measure_union_le _ _).trans ((add_le_add hB_lt.le hD_lt.le).trans_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hgs : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)
    exact ne_top_of_le_ne_top (ne_of_lt (by simpa using hgs.tsum_ofReal_lt_top)) (tsum_le_tsum hle)
  refine ⟨f, hf_mem, ?_⟩
  filter_upwards [ae_eventually_notMem htsum, ae_all_iff.mpr fun k ↦ (d k).hlim] with x hx_bc hx_lim
  obtain ⟨k, hk⟩ := eventually_atTop.mp hx_bc
  have hxk1 : x ∉ B (k + 1) ∧ x ∉ D k :=
    ⟨fun h ↦ hk (k + 1) (Nat.le_succ k) (Or.inl h), fun h ↦ hk k le_rfl (Or.inr h)⟩
  apply not_converges_of_flowAvgOsc_pos s f
  have hg_abs : ∀ m y, |g m y| ≤ 1 := fun m y ↦ abs_le.mpr
    ⟨by linarith [(hg_bd m y).1], by linarith [(hg_bd m y).2, hr_pos m]⟩
  have htail : ∀ m y, |(f - g m) y| ≤ r m := fun m y ↦ abs_le.mpr
    ⟨by change -r m ≤ f y - g m y; linarith [(hf_bd m y).1, hr_pos m],
      by change f y - g m y ≤ r m; linarith [(hf_bd m y).2]⟩
  by_cases hosc0 : 0 < flowAvgOsc s (g (k + 1)) x
  · have hge_eta : (d k).η ≤ flowAvgOsc s (g (k + 1)) x := by
      by_contra hlt; push Not at hlt; exact hxk1.2 ⟨hosc0, hlt⟩
    rw [show f = g (k + 1) + (f - g (k + 1)) by ext y; simp]
    linarith [flowAvgOsc_add_ge_of_bounded s (hg_abs (k + 1)) zero_le_one
      (htail (k + 1)) (hr_pos (k + 1)).le x, hr_eq k ▸ (d k).hη_gt]
  · have hosc_eq0 : flowAvgOsc s (g (k + 1)) x = 0 :=
      le_antisymm (not_lt.mp hosc0) (flowAvgOsc_nonneg_of_bounded s (hg_abs (k + 1)) zero_le_one x)
    have hinf_lt : liminf (fun N ↦ flowSubseqAverage s ((d (k + 1)).E.indicator 1) N x) atTop <
        δ / 2 := by by_contra hge; push Not at hge; exact hxk1.1 hge
    have hstep_osc := flowAvgOsc_smul_indicator_ge s (d (k + 1)).hc (hx_lim (k + 1)) hinf_lt
    have hgk2_osc : (d (k + 1)).c * δ / 2 < flowAvgOsc s (g (k + 2)) x := by
      rw [hg_eq (k + 1)]
      exact hstep_osc.trans_le (flowAvgOsc_add_ge_of_zero s (hg_abs (k + 1)) zero_le_one
        (fun y ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]; rw [abs_mul, abs_of_pos (d (k + 1)).hc]
          have h0 : 0 ≤ (d (k + 1)).E.indicator (1 : X → ℝ) y :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
          have h1 : (d (k + 1)).E.indicator (1 : X → ℝ) y ≤ 1 :=
            Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) y
          exact mul_le_of_le_one_right (d (k + 1)).hc.le (abs_le.mpr ⟨by linarith, h1⟩))
        (d (k + 1)).hc.le hosc_eq0)
    rw [show f = g (k + 2) + (f - g (k + 2)) by ext y; simp]
    linarith [flowAvgOsc_add_ge_of_bounded s (hg_abs (k + 2)) zero_le_one
      (htail (k + 2)) (hr_pos (k + 2)).le x, hr_eq (k + 1) ▸ (d (k + 1)).hc_gt,
      mul_pos (d (k + 1)).hc hδ]

/-- If a subsequence `s ∘ φ` (`StrictMono φ`) is `δ`-sweeping out (`0 < δ`) and the index set
`Set.range φ` has positive lower density strictly exceeding `η / δ` (with `0 < η`), then `s` is
`η`-sweeping out. -/
theorem isDeltaSweepingOut_of_subseq_relLowerDensity {s : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hsb : IsDeltaSweepingOut.{u} δ (s ∘ φ))
    (hdens : η < δ * relLowerDensity id (Set.range φ)) :
    IsDeltaSweepingOut.{u} η s := by
  classical
  intro X _ _ μ _ _ _ _ haper ε hε
  obtain ⟨E, hEm, hEμ, hlim⟩ := hsb μ haper ε hε
  refine ⟨E, hEm, hEμ, hlim.mono fun x hx ↦ ?_⟩
  let r : ℝ := η / δ
  have hr_pos : 0 < r := div_pos hη hδ
  have hr_lt : r < relLowerDensity id (Set.range φ) := (div_lt_iff₀ hδ).mpr (by linarith)
  rw [relLowerDensity_def] at hr_lt
  have hev : ∀ᶠ N : ℕ in atTop,
      r < (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (Set.range φ).indicator 1 (id k) :=
    Filter.eventually_lt_of_lt_liminf hr_lt
      (indicator_avg_bdd id (Set.range φ)).2
  have hsum_eq : ∀ M : ℕ,
      ∑ k ∈ Finset.range (φ M + 1), (Set.range φ).indicator (1 : ℕ → ℝ) (id k) = (M + 1 : ℝ) := by
    intro M
    have hset : (Finset.range (φ M + 1)).filter (fun k ↦ k ∈ Set.range φ) =
        (Finset.range (M + 1)).image φ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, m, rfl⟩
        refine ⟨m, ?_, rfl⟩
        exact Nat.lt_succ_iff.mpr (hφ.le_iff_le.mp (Nat.lt_succ_iff.mp hk))
      · rintro ⟨m, hm, rfl⟩
        exact ⟨Nat.lt_succ_iff.mpr (hφ.monotone (Nat.lt_succ_iff.mp hm)), m, rfl⟩
    have hfilt : ∑ k ∈ Finset.range (φ M + 1), (Set.range φ).indicator (1 : ℕ → ℝ) k =
        ∑ _k ∈ (Finset.range (φ M + 1)).filter (fun k ↦ k ∈ Set.range φ), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ Set.range φ <;> simp [hk]
    simp only [id_eq] at hfilt ⊢
    rw [hfilt, hset, Finset.sum_const, Finset.card_image_of_injective _ hφ.injective,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have hev_M : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ r < (M : ℝ) / ((φ (M - 1) : ℝ) + 1) := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually_ge_atTop N₀)
    refine eventually_atTop.mpr ⟨M₀ + 1, fun M hM ↦ ⟨by omega, ?_⟩⟩
    have hM1 : 1 ≤ M := by omega
    have hleN : N₀ ≤ φ (M - 1) + 1 := (hM₀ (M - 1) (by omega)).trans (Nat.le_succ _)
    have hratio := hN₀ (φ (M - 1) + 1) hleN
    rw [hsum_eq (M - 1)] at hratio
    have hMcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hM1]
    rw [hMcast, Nat.cast_add, Nat.cast_one, inv_mul_eq_div] at hratio
    exact hratio
  have havg_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun N ↦
      (indicator_avg_bounds (fun k ↦ s k +ᵥ x) E N).2)⟩
  have hsub_bdd : IsBoundedUnder (· ≥ ·) atTop
      (fun M ↦ flowSubseqAverage (s ∘ φ) (E.indicator 1) M x) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun M ↦
      (indicator_avg_bounds (fun m ↦ s (φ m) +ᵥ x) E M).1)⟩
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_div : c / r < δ :=
    (div_lt_iff₀ hr_pos).mpr (hc.trans_eq (by rw [mul_div_cancel₀ _ hδ.ne']))
  have hfreq : ∃ᶠ M : ℕ in atTop, c / r < flowSubseqAverage (s ∘ φ) (E.indicator 1) M x :=
    frequently_lt_of_lt_limsup hsub_bdd.isCoboundedUnder_le (hc_div.trans_le hx)
  have hfreq_s : ∃ᶠ N : ℕ in atTop, c ≤ flowSubseqAverage s (E.indicator 1) N x := by
    rw [frequently_atTop] at hfreq ⊢
    intro K
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_M
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually_ge_atTop K)
    obtain ⟨M, hM_ge, hM_gt⟩ := hfreq (max M₀ (M₁ + 1))
    obtain ⟨hM_pos, hM_rat⟩ := hM₀ M ((le_max_left _ _).trans hM_ge)
    have hK_le : K ≤ φ (M - 1) + 1 :=
      (hM₁ (M - 1) (by omega)).trans (Nat.le_succ _)
    refine ⟨φ (M - 1) + 1, hK_le, ?_⟩
    have havg_nn : 0 ≤ flowSubseqAverage (s ∘ φ) (E.indicator 1) M x :=
      (indicator_avg_bounds (fun m ↦ s (φ m) +ᵥ x) E M).1
    have hmul_le : c ≤ ((M : ℝ) / ((φ (M - 1) : ℝ) + 1)) *
        flowSubseqAverage (s ∘ φ) (E.indicator 1) M x := by
      have hc1 : c ≤ r * flowSubseqAverage (s ∘ φ) (E.indicator 1) M x := by
        have := (mul_lt_mul_of_pos_left hM_gt hr_pos).le
        rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
      exact hc1.trans (mul_le_mul_of_nonneg_right hM_rat.le havg_nn)
    refine hmul_le.trans ?_
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_eq : ((M : ℝ) / ((φ (M - 1) : ℝ) + 1)) *
        flowSubseqAverage (s ∘ φ) (E.indicator 1) M x =
        (((φ (M - 1) : ℝ) + 1))⁻¹ * ∑ m ∈ Finset.range M, E.indicator 1 (s (φ m) +ᵥ x) := by
      rw [flowSubseqAverage_def]
      simp only [Function.comp_apply]
      field_simp [hM_ne]
    rw [hsub_eq, flowSubseqAverage_def, Nat.cast_add, Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
    have himg : (Finset.range M).image φ ⊆ Finset.range (φ (M - 1) + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm ⊢
      exact Nat.lt_succ_iff.mpr (hφ.monotone (by omega))
    calc ∑ m ∈ Finset.range M, E.indicator (1 : X → ℝ) (s (φ m) +ᵥ x)
        = ∑ k ∈ (Finset.range M).image φ, E.indicator (1 : X → ℝ) (s k +ᵥ x) :=
          (Finset.sum_image (f := fun k ↦ E.indicator (1 : X → ℝ) (s k +ᵥ x))
            fun a _ b _ hab ↦ hφ.injective hab).symm
      _ ≤ ∑ k ∈ Finset.range (φ (M - 1) + 1), E.indicator (1 : X → ℝ) (s k +ᵥ x) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  exact le_limsup_of_frequently_le hfreq_s havg_bdd

/-- If a subsequence `s ∘ φ` (`StrictMono φ`) is `δ`-sweeping out (`0 < δ`) and the index set
`Set.range φ` has positive lower density (`0 < relLowerDensity id (Set.range φ)`), then `s` is
universally `L^p`-bad for flows for every `p : ENNReal`. -/
theorem isFlowUniversallyBad_of_subseq_relLowerDensity {s : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {δ : ℝ} (hδ : 0 < δ) (hsb : IsDeltaSweepingOut.{u} δ (s ∘ φ))
    (hdens : 0 < relLowerDensity id (Set.range φ)) (p : ENNReal) :
    IsFlowUniversallyBad.{u} p s := by
  intro X _ _ μ _ _ _ _ haper
  let η : ℝ := (δ * relLowerDensity id (Set.range φ)) / 2
  have hη_pos : 0 < η := half_pos (mul_pos hδ hdens)
  have hη_lt : η < δ * relLowerDensity id (Set.range φ) :=
    half_lt_self (mul_pos hδ hdens)
  exact isFlowUniversallyBad_of_isDeltaSweepingOut.{u} hη_pos
    (isDeltaSweepingOut_of_subseq_relLowerDensity.{u} hφ hδ hη_pos hsb hη_lt) p μ haper

/-- For an injective sequence `s : ℕ → ℝ`, if a subsequence `s ∘ φ` (`StrictMono φ`) is
`δ`-sweeping out (`0 < δ`) and has positive relative lower density `0 < relLowerDensity s
(Set.range (s ∘ φ))`, then `s` is universally `L^p`-bad for flows for every `p : ENNReal`. -/
theorem isFlowUniversallyBad_of_subseq_relLowerDensity_of_injective {s : ℕ → ℝ}
    (hs_inj : Function.Injective s) {φ : ℕ → ℕ} (hφ : StrictMono φ) {δ : ℝ} (hδ : 0 < δ)
    (hsb : IsDeltaSweepingOut.{u} δ (s ∘ φ))
    (hdens : 0 < relLowerDensity s (Set.range (s ∘ φ))) (p : ENNReal) :
    IsFlowUniversallyBad.{u} p s := by
  intro X _ _ μ _ _ _ _ haper
  have hrel : relLowerDensity id (Set.range φ) = relLowerDensity s (Set.range (s ∘ φ)) := by
    simp only [relLowerDensity_def, id_eq]
    congr 1; ext N; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ Set.range φ
    · obtain ⟨m, rfl⟩ := hk
      simp
    · have hnk : s k ∉ Set.range (s ∘ φ) := by
        rintro ⟨m, hm⟩
        exact hk ⟨m, hs_inj hm⟩
      simp [hk, hnk]
  exact isFlowUniversallyBad_of_subseq_relLowerDensity.{u} hφ hδ hsb (hrel ▸ hdens) p μ haper

end IrrationalTorusAndRemarkA

/-! ### 4. Del Junco--Rosenblatt Baire-Category Upgrade (Remark (b)) -/

section DelJuncoRosenblatt

private noncomputable def seqAvg {X : Type*} (T : ℕ → X → X) (E : Set X) (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, E.indicator 1 (T k x)
private lemma measurable_seqAvg {X : Type*} [MeasurableSpace X] {T : ℕ → X → X}
    (hTm : ∀ n, Measurable (T n)) {E : Set X} (hE : MeasurableSet E) (N : ℕ) :
    Measurable (seqAvg T E N) := by
  rw [funext (fun x ↦ rfl : ∀ x, seqAvg T E N x = _)]
  exact (Finset.measurable_sum _ fun k _ ↦ (measurable_one.indicator hE).comp (hTm k)).const_mul _
private lemma seqAvg_bounds {X : Type*} (T : ℕ → X → X) (E : Set X) (N : ℕ) (x : X) :
    0 ≤ seqAvg T E N x ∧ seqAvg T E N x ≤ 1 := indicator_avg_bounds (fun k ↦ T k x) E N
private lemma seqAvg_bdd {X : Type*} (T : ℕ → X → X) (E : Set X) (x : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ seqAvg T E N x) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun N ↦ seqAvg T E N x) := indicator_avg_bdd (fun k ↦ T k x) E
private lemma seqAvg_mono_set {X : Type*} (T : ℕ → X → X) {A B : Set X} (hAB : A ⊆ B)
    (N : ℕ) (x : X) : seqAvg T A N x ≤ seqAvg T B N x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) (T k x))
    (inv_nonneg.mpr (Nat.cast_nonneg N))
private lemma seqAvg_diff_le_one_sub {X : Type*} (T : ℕ → X → X) (A S : Set X) (N : ℕ)
    (hN : 1 ≤ N) (x : X) : seqAvg T (A \ S) N x ≤ 1 - seqAvg T S N x := by
  have hdisj : ∀ k, (A \ S).indicator (1 : X → ℝ) (T k x) + S.indicator 1 (T k x) ≤ 1 := fun k ↦ by
    by_cases hS : T k x ∈ S
    · simp [hS]
    · by_cases hA : T k x ∈ A <;> simp [hA, hS]
  have hsum : ∑ k ∈ Finset.range N, (A \ S).indicator (1 : X → ℝ) (T k x) +
      ∑ k ∈ Finset.range N, S.indicator 1 (T k x) ≤ (N : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact (Finset.sum_le_sum fun k _ ↦ hdisj k).trans_eq (by simp)
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : seqAvg T (A \ S) N x + seqAvg T S N x ≤ 1 := by
    simp only [seqAvg, ← mul_add]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  linarith
private lemma measure_seqAvg_ne_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → X → X} (hT : ∀ n, MeasurePreserving (T n) μ μ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (N₀ : ℕ) :
    μ {x : X | ∃ N ≤ N₀, seqAvg T A N x ≠ seqAvg T B N x} ≤ (N₀ : ℝ≥0∞) * μ (A ∆ B) := by
  have hsub : {x : X | ∃ N ≤ N₀, seqAvg T A N x ≠ seqAvg T B N x} ⊆
      ⋃ k ∈ Finset.range N₀, (T k) ⁻¹' (A ∆ B) := by
    intro x ⟨N, hNN₀, hne⟩; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists, Finset.mem_range] at hnot
    apply hne; simp only [seqAvg]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnotmem : T k x ∉ A ∆ B := hnot k ((Finset.mem_range.mp hk).trans_le hNN₀)
    simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hnotmem
    by_cases hTA : T k x ∈ A
    · simp [hTA, hnotmem.1 hTA]
    · have hTB : T k x ∉ B := fun h ↦ hTA (hnotmem.2 h); simp [hTA, hTB]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ k ∈ Finset.range N₀, μ ((T k) ⁻¹' (A ∆ B)) = μ (A ∆ B) := fun k _ ↦
    (hT k).measure_preimage (hA.symmDiff hB).nullMeasurableSet
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private lemma measure_sub_sub_measure_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S₁ S₂ : Set X) : μ S₁ ≤ μ S₂ + μ (S₁ \ S₂) := by
  refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le S₂ (S₁ \ S₂))
  by_cases hx2 : x ∈ S₂
  · exact Or.inl hx2
  · exact Or.inr ⟨hx, hx2⟩
private lemma jr_tail_one_of_super {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℕ → X → X} (hTm : ∀ n, Measurable (T n))
    {E : Set X} (hEm : MeasurableSet E) {P : ℝ → Prop} (hPm : MeasurableSet {r : ℝ | P r})
    (hmem : ∀ M (j : ℕ), ∃ N₀ : ℕ, M ≤ N₀ ∧ ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹) <
      μ {x : X | ∃ N ∈ Finset.Icc M N₀, P (seqAvg T E N x)}) :
    ∀ᵐ x ∂μ, ∀ M, ∃ N ≥ M, P (seqAvg T E N x) := by
  let H : ℕ → Set X := fun M ↦ {x : X | ∃ N ≥ M, P (seqAvg T E N x)}
  have hH_meas : ∀ M, MeasurableSet (H M) := fun M ↦ by
    have : H M = ⋃ N ∈ Set.Ici M, (seqAvg T E N) ⁻¹' {r | P r} := by ext; simp [H]
    exact this ▸ MeasurableSet.biUnion (Set.to_countable _) fun N _ ↦
      hPm.preimage (measurable_seqAvg hTm hEm N)
  have hH_anti : Antitone H := fun m n hmn x ⟨N, hNn, hP⟩ ↦ ⟨N, hmn.trans hNn, hP⟩
  have hH_one : ∀ M, μ (H M) = 1 := fun M ↦ by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
    have h_inv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹)) atTop (nhds 1) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub h_inv)
    refine le_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
    obtain ⟨N₀, _, hgt⟩ := hmem M j
    exact hgt.le.trans (measure_mono fun x ⟨N, hN, hP⟩ ↦ ⟨N, (Finset.mem_Icc.mp hN).1, hP⟩)
  have hInter_one : μ (⋂ M, H M) = 1 := tendsto_nhds_unique
    (tendsto_measure_iInter_atTop (fun M ↦ (hH_meas M).nullMeasurableSet) hH_anti
      ⟨0, measure_ne_top μ _⟩)
    (tendsto_const_nhds.congr fun M ↦ (hH_one M).symm)
  have hfull : ∀ᵐ x ∂μ, x ∈ ⋂ M, H M := by
    rw [eventually_mem_set, mem_ae_iff, measure_compl (MeasurableSet.iInter hH_meas)
      (measure_ne_top μ _), measure_univ, hInter_one, tsub_self]
  exact hfull.mono fun x hx M ↦ Set.mem_iInter.mp hx M
private noncomputable def maRep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : Lp ℝ 1 μ) : Set X := (Lp.aestronglyMeasurable a).aemeasurable.mk a ⁻¹' {(1 : ℝ)}
private lemma maRep_measurableSet {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : Lp ℝ 1 μ) : MeasurableSet (maRep a) :=
  (Lp.aestronglyMeasurable a).aemeasurable.measurable_mk (measurableSet_singleton 1)
private noncomputable def maMk {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (A : Set X) (hA : MeasurableSet A) : Lp ℝ 1 μ :=
  indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℝ)
private lemma coeFn_maMk {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) :
    (maMk μ A hA : X → ℝ) =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
private def jrSubspace {X : Type*} [MeasurableSpace X] (μ : Measure X) (ε' : ℝ) :
    Set (Lp ℝ 1 μ) := {a | ∀ᵐ x ∂μ, a x = 0 ∨ a x = 1} ∩ {a | ‖a‖ ≤ ε'}
private lemma maRep_mk {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : Lp ℝ 1 μ} (ha : ∀ᵐ x ∂μ, a x = 0 ∨ a x = 1) :
    maMk μ (maRep a) (maRep_measurableSet a) = a := by
  refine Lp.ext ?_; have hfm := (Lp.aestronglyMeasurable a).aemeasurable
  filter_upwards [coeFn_maMk (maRep_measurableSet a), hfm.ae_eq_mk, ha] with x hxA hxmk h01
  rw [hxA]; rcases h01 with h0 | h1
  · have hxnot : x ∉ maRep a := by simp [maRep, hxmk.symm.trans h0]
    rw [indicator_of_notMem hxnot, h0]
  · have hxmem : x ∈ maRep a := by simp [maRep, hxmk.symm.trans h1]
    rw [indicator_of_mem hxmem, h1]
private lemma norm_maMk {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) : ‖maMk μ A hA‖ = (μ A).toReal := by
  simp [maMk, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, measureReal_def]
private lemma dist_maMk {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    dist (maMk μ A hA) (maMk μ B hB) = (μ (A ∆ B)).toReal := by
  simp [maMk, dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, measureReal_def]
private lemma maMk_mem_jrSubspace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε' : ℝ} (hε' : 0 ≤ ε') {F : Set X} (hFm : MeasurableSet F)
    (hFμ : μ F ≤ ENNReal.ofReal ε') : maMk μ F hFm ∈ jrSubspace μ ε' :=
  ⟨by filter_upwards [coeFn_maMk hFm] with x hx; rw [hx]; by_cases hxF : x ∈ F <;> simp [hxF], by
    change ‖maMk μ F hFm‖ ≤ ε'; rw [norm_maMk]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ F) hε').mp hFμ⟩
private lemma measure_maRep_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε' : ℝ} (hε' : 0 ≤ ε') {a : Lp ℝ 1 μ} (ha : a ∈ jrSubspace μ ε') :
    μ (maRep a) ≤ ENNReal.ofReal ε' := by
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hε').mpr ?_
  rw [← norm_maMk (maRep_measurableSet a), maRep_mk ha.1]; exact ha.2
private lemma symmDiff_maRep_maMk_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : Set X} (hFm : MeasurableSet F) :
    μ (F ∆ maRep (maMk μ F hFm)) = 0 := by
  have h01 : ∀ᵐ x ∂μ, (maMk μ F hFm : X → ℝ) x = 0 ∨ (maMk μ F hFm : X → ℝ) x = 1 := by
    filter_upwards [coeFn_maMk hFm] with x hx; rw [hx]; by_cases hxF : x ∈ F <;> simp [hxF]
  have h0 : (μ (F ∆ maRep (maMk μ F hFm))).toReal = 0 := by
    rw [← dist_maMk hFm (maRep_measurableSet _), maRep_mk h01, dist_self]
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
private lemma jrSubspace_completeSpace {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ε' : ℝ) : CompleteSpace ↥(jrSubspace μ ε') := by
  have hc1 : IsClosed {a : Lp ℝ 1 μ | ∀ᵐ x ∂μ, a x = 0 ∨ a x = 1} := by
    refine IsSeqClosed.isClosed fun u f hu h_tendsto ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
    have hclosed : IsClosed ({0, 1} : Set ℝ) := (Set.finite_singleton 1 |>.insert 0).isClosed
    filter_upwards [ae_all_iff.2 fun k ↦ hu (φ k), hφ] with x hx hlim
    simpa using hclosed.mem_of_tendsto hlim (Eventually.of_forall hx)
  exact (hc1.inter (isClosed_Iic.preimage continuous_norm)).completeSpace_coe

private def jrWindow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : ℕ → X → X) (ε' : ℝ) (P : ℝ → Prop) (j M : ℕ) : Set ↥(jrSubspace μ ε') :=
  {a | ∃ N₀ : ℕ, M ≤ N₀ ∧ ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹) <
    μ {x : X | ∃ N ∈ Finset.Icc M N₀, P (seqAvg T (maRep a.1) N x)}}

private lemma jrWindow_isOpen {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℕ → X → X} (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (ε' : ℝ) (P : ℝ → Prop) (j M : ℕ) : IsOpen (jrWindow (μ := μ) T ε' P j M) := by
  rw [Metric.isOpen_iff]; rintro ⟨a, ha⟩ ⟨N₀, hMN₀, hgt⟩
  let G_a : Set X := {x : X | ∃ N ∈ Finset.Icc M N₀, P (seqAvg T (maRep a) N x)}
  let θ : ℝ≥0∞ := ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹)
  have hGa_fin : μ G_a ≠ ∞ := measure_ne_top μ G_a
  have hslack_pos : 0 < (μ G_a - θ).toReal :=
    ENNReal.toReal_pos (tsub_pos_of_lt hgt).ne' (ne_top_of_le_ne_top hGa_fin tsub_le_self)
  let r : ℝ := (μ G_a - θ).toReal / ((N₀ : ℝ) + 1)
  have hr_pos : 0 < r := div_pos hslack_pos (by positivity)
  refine ⟨r, hr_pos, fun ⟨b, hb⟩ hdist ↦ ⟨N₀, hMN₀, ?_⟩⟩
  change dist b a < r at hdist
  have hdist_eq : μ (maRep a ∆ maRep b) = ENNReal.ofReal (dist a b) := by
    rw [← maRep_mk ha.1, ← maRep_mk hb.1,
      dist_maMk (maRep_measurableSet a) (maRep_measurableSet b),
      maRep_mk ha.1, maRep_mk hb.1, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hmul_lt : (N₀ : ℝ≥0∞) * μ (maRep a ∆ maRep b) < μ G_a - θ := by
    rw [hdist_eq]; rw [dist_comm] at hdist
    have hpos1 : (N₀ : ℝ≥0∞) + 1 ≠ 0 := by simp
    have htop1 : (N₀ : ℝ≥0∞) + 1 ≠ ∞ := by simp
    have h1 : ENNReal.ofReal (dist a b) * (N₀ : ℝ≥0∞) < ENNReal.ofReal r * ((N₀ : ℝ≥0∞) + 1) :=
      (mul_le_mul_of_nonneg_left (le_self_add : (N₀ : ℝ≥0∞) ≤ (N₀ : ℝ≥0∞) + 1) bot_le).trans_lt
        (ENNReal.mul_lt_mul_left hpos1 htop1 (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hdist))
    rw [mul_comm] at h1; refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_mul hr_pos.le]
    dsimp only [r]
    rw [div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hGa_fin tsub_le_self)]
  let G_b : Set X := {x : X | ∃ N ∈ Finset.Icc M N₀, P (seqAvg T (maRep b) N x)}
  have hsub_ab : G_a \ G_b ⊆ {x : X | ∃ N ≤ N₀, seqAvg T (maRep a) N x ≠ seqAvg T (maRep b) N x} :=
    fun x ⟨⟨N, hN, hPA⟩, hnotB⟩ ↦ ⟨N, (Finset.mem_Icc.mp hN).2, fun h ↦ hnotB ⟨N, hN, h ▸ hPA⟩⟩
  have hGa_le : μ G_a ≤ μ G_b + (N₀ : ℝ≥0∞) * μ (maRep a ∆ maRep b) :=
    (measure_sub_sub_measure_le G_a G_b).trans (add_le_add_right
      ((measure_mono hsub_ab).trans
        (measure_seqAvg_ne_le hT (maRep_measurableSet a) (maRep_measurableSet b) N₀)) _)
  by_contra hle
  have hbad : μ G_a < θ + (μ G_a - θ) :=
    (hGa_le.trans (add_le_add_left (not_lt.mp hle) _)).trans_lt
      (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hmul_lt)
  rw [add_tsub_cancel_of_le hgt.le] at hbad; exact lt_irrefl _ hbad

private lemma mem_jrWindow_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℕ → X → X} (hT : ∀ n, MeasurePreserving (T n) μ μ)
    {ε' : ℝ} {F : Set X} (hFm : MeasurableSet F)
    (hF_mem : maMk μ F hFm ∈ jrSubspace μ ε') (P : ℝ → Prop) (j M : ℕ)
    (hev : ∀ᵐ x ∂μ, ∃ N₀ ≥ M, ∃ N ∈ Finset.Icc M N₀, P (seqAvg T F N x)) :
    (⟨maMk μ F hFm, hF_mem⟩ : ↥(jrSubspace μ ε')) ∈ jrWindow T ε' P j M := by
  let G : ℕ → Set X := fun N₀ ↦ {x : X | ∃ N ∈ Finset.Icc M N₀, P (seqAvg T F N x)}
  have hG_mono : Monotone G := fun m n hmn x ⟨N, hN, hP⟩ ↦
    ⟨N, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hN).1, (Finset.mem_Icc.mp hN).2.trans hmn⟩, hP⟩
  have hG_iUnion : μ (⋃ N₀, G N₀) = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (Eventually.set_eq (hev.mono fun x ⟨N₀, _, hN⟩ ↦ by
      simp only [Set.mem_iUnion, G, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ⟨N₀, hN⟩))
  have htend := tendsto_measure_iUnion_atTop (μ := μ) hG_mono
  rw [hG_iUnion] at htend
  have h1_lt : ENNReal.ofReal (1 - ((j : ℝ) + 1)⁻¹) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (sub_lt_self 1 (by positivity))
  obtain ⟨N₀, hN₀_gt, hN₀_ge⟩ := ((htend.eventually (lt_mem_nhds h1_lt)).and
    (eventually_ge_atTop M)).exists
  refine ⟨N₀, hN₀_ge, ?_⟩
  let B := maRep (maMk μ F hFm)
  have hFB0 : μ (F ∆ B) = 0 := symmDiff_maRep_maMk_null hFm
  have hdiff0 : μ {x : X | ∃ N ≤ N₀, seqAvg T F N x ≠ seqAvg T B N x} = 0 :=
    le_antisymm ((measure_seqAvg_ne_le hT hFm (maRep_measurableSet _) N₀).trans
      (by rw [hFB0, mul_zero])) bot_le
  let GB : Set X := {x : X | ∃ N ∈ Finset.Icc M N₀, P (seqAvg T B N x)}
  have hsub : G N₀ \ GB ⊆ {x : X | ∃ N ≤ N₀, seqAvg T F N x ≠ seqAvg T B N x} :=
    fun x ⟨⟨N, hN, hPF⟩, hnotB⟩ ↦ ⟨N, (Finset.mem_Icc.mp hN).2, fun h ↦ hnotB ⟨N, hN, h ▸ hPF⟩⟩
  exact hN₀_gt.trans_le ((measure_sub_sub_measure_le (G N₀) GB).trans
    (by rw [measure_mono_null hsub hdiff0, add_zero]))

private lemma jrWindow_upper_dense {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasureTheory.IsAtomless μ] {T : ℕ → X → X}
    (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hsweep : ∀ ε : ℝ, 0 < ε → ∃ S : Set X, MeasurableSet S ∧ μ S < ENNReal.ofReal ε ∧
      ∀ᵐ x ∂μ, (1 : ℝ) ≤ limsup (fun N : ℕ ↦ seqAvg T S N x) atTop)
    {ε' : ℝ} (hε'_pos : 0 < ε') (k j M : ℕ) :
    Dense (jrWindow (μ := μ) T ε' (fun v ↦ 1 - ((k : ℝ) + 1)⁻¹ < v) j M) := by
  rw [Metric.dense_iff]; rintro ⟨a, haK⟩ r hr
  let η : ℝ := min (r / 2) (ε' / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr) (half_pos hε'_pos)
  have hη_le : η ≤ ε' := (min_le_right _ _).trans (half_le_self hε'_pos.le)
  have hA_le : μ (maRep a) ≤ ENNReal.ofReal ε' := measure_maRep_le hε'_pos.le haK
  obtain ⟨A', hA'm, hA'sub, hA'μ, hA'diff⟩ : ∃ A', MeasurableSet A' ∧ A' ⊆ maRep a ∧
      μ A' ≤ ENNReal.ofReal (ε' - η) ∧ μ (maRep a \ A') ≤ ENNReal.ofReal (r / 2) := by
    by_cases hbig : ENNReal.ofReal (ε' - η) < μ (maRep a)
    · obtain ⟨A', hA'm, hA'sub, hA'eq⟩ :=
        MeasureTheory.IsAtomless.exists_subset_measure_eq (maRep_measurableSet a) hbig.le
      refine ⟨A', hA'm, hA'sub, hA'eq.le, ?_⟩
      rw [measure_sdiff hA'sub hA'm.nullMeasurableSet (measure_ne_top μ A'), hA'eq]
      exact (tsub_le_tsub_right hA_le _).trans (by
        rw [← ENNReal.ofReal_sub _ (sub_nonneg.mpr hη_le)]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (r / 2) (ε' / 2)]))
    · exact ⟨maRep a, maRep_measurableSet a, Subset.rfl, not_lt.mp hbig, by simp⟩
  let δ₁ : ℝ := min (r / 2) η
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hr) hη_pos
  obtain ⟨S, hSm, hSμ, hSlim⟩ := hsweep δ₁ hδ₁_pos
  let F : Set X := A' ∪ S
  have hFm : MeasurableSet F := hA'm.union hSm
  have hF_mem : maMk μ F hFm ∈ jrSubspace μ ε' := by
    refine maMk_mem_jrSubspace hε'_pos.le hFm ?_
    refine (measure_union_le A' S).trans ((add_le_add hA'μ hSμ.le).trans ?_)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hη_le) hδ₁_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right (r / 2) η])
  have hF_dist : dist (⟨maMk μ F hFm, hF_mem⟩ : ↥(jrSubspace μ ε')) ⟨a, haK⟩ < r := by
    change dist (maMk μ F hFm) a < r
    rw [← maRep_mk haK.1, dist_maMk hFm (maRep_measurableSet a)]
    have hsymm : F ∆ maRep a ⊆ (maRep a \ A') ∪ S := fun x hx ↦ hx.elim
      (fun ⟨hxF, hxA⟩ ↦ Or.inr (hxF.resolve_left fun hxA' ↦ hxA (hA'sub hxA')))
      (fun ⟨hxA, hxF⟩ ↦ Or.inl ⟨hxA, fun hxA' ↦ hxF (Or.inl hxA')⟩)
    have h1 : μ (maRep a \ A') + μ S < ENNReal.ofReal (r / 2) + ENNReal.ofReal δ₁ :=
      ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ _) hA'diff hSμ
    have h2 : ENNReal.ofReal (r / 2) + ENNReal.ofReal δ₁ ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (half_pos hr).le hδ₁_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (r / 2) η])
    have hμ_lt : μ (F ∆ maRep a) < ENNReal.ofReal r :=
      (measure_mono hsymm).trans_lt ((measure_union_le _ _).trans_lt (h1.trans_le h2))
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
      hμ_lt).trans_eq (ENNReal.toReal_ofReal hr.le)
  refine ⟨⟨maMk μ F hFm, hF_mem⟩, Metric.mem_ball.mpr hF_dist,
    mem_jrWindow_of_ae hT hFm hF_mem (fun v ↦ 1 - ((k : ℝ) + 1)⁻¹ < v) j M ?_⟩
  filter_upwards [hSlim] with x hx
  have hF_lim : (1 : ℝ) ≤ limsup (fun N ↦ seqAvg T F N x) atTop :=
    hx.trans (limsup_le_limsup (Eventually.of_forall fun N ↦
      seqAvg_mono_set T subset_union_right N x)
      (seqAvg_bdd T S x).2.isCoboundedUnder_le (seqAvg_bdd T F x).1)
  have hinv_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hfreq := frequently_lt_of_lt_limsup (seqAvg_bdd T F x).2.isCoboundedUnder_le
    ((sub_lt_self 1 hinv_pos).trans_le hF_lim)
  obtain ⟨N, hNgt, hNM⟩ := (hfreq.and_eventually (eventually_ge_atTop M)).exists
  exact ⟨N, hNM, N, Finset.mem_Icc.mpr ⟨hNM, le_rfl⟩, hNgt⟩

private lemma jrWindow_lower_dense {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℕ → X → X} (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hsweep : ∀ ε : ℝ, 0 < ε → ∃ S : Set X, MeasurableSet S ∧ μ S < ENNReal.ofReal ε ∧
      ∀ᵐ x ∂μ, (1 : ℝ) ≤ limsup (fun N : ℕ ↦ seqAvg T S N x) atTop)
    {ε' : ℝ} (hε'_pos : 0 < ε') (k j M : ℕ) :
    Dense (jrWindow (μ := μ) T ε' (fun v ↦ v < ((k : ℝ) + 1)⁻¹) j M) := by
  rw [Metric.dense_iff]; rintro ⟨a, haK⟩ r hr
  obtain ⟨S, hSm, hSμ, hSlim⟩ := hsweep r hr
  let F : Set X := maRep a \ S
  have hFm : MeasurableSet F := (maRep_measurableSet a).diff hSm
  have hF_mem : maMk μ F hFm ∈ jrSubspace μ ε' :=
    maMk_mem_jrSubspace hε'_pos.le hFm
      ((measure_mono Set.sdiff_subset).trans (measure_maRep_le hε'_pos.le haK))
  have hF_dist : dist (⟨maMk μ F hFm, hF_mem⟩ : ↥(jrSubspace μ ε')) ⟨a, haK⟩ < r := by
    change dist (maMk μ F hFm) a < r
    rw [← maRep_mk haK.1, dist_maMk hFm (maRep_measurableSet a)]
    have hsymm : F ∆ maRep a ⊆ S := fun x hx ↦ hx.elim (fun ⟨hxF, hxA⟩ ↦ False.elim (hxA hxF.1))
      (fun ⟨hxA, hxF⟩ ↦ by by_contra hxS; exact hxF ⟨hxA, hxS⟩)
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
      ((measure_mono hsymm).trans_lt hSμ)).trans_eq (ENNReal.toReal_ofReal hr.le)
  refine ⟨⟨maMk μ F hFm, hF_mem⟩, Metric.mem_ball.mpr hF_dist,
    mem_jrWindow_of_ae hT hFm hF_mem (fun v ↦ v < ((k : ℝ) + 1)⁻¹) j M ?_⟩
  filter_upwards [hSlim] with x hx
  have hinv_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hfreq := frequently_lt_of_lt_limsup (seqAvg_bdd T S x).2.isCoboundedUnder_le
    ((sub_lt_self 1 hinv_pos).trans_le hx)
  obtain ⟨N, hNgt, hNM⟩ := (hfreq.and_eventually (eventually_ge_atTop (max M 1))).exists
  exact ⟨N, (le_max_left M 1).trans hNM, N,
    Finset.mem_Icc.mpr ⟨(le_max_left M 1).trans hNM, le_rfl⟩,
    by linarith [seqAvg_diff_le_one_sub T (maRep a) S N ((le_max_right M 1).trans hNM) x]⟩

private lemma exists_jrSubspace_oscillating {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasureTheory.IsAtomless μ] {T : ℕ → X → X}
    (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hsweep : ∀ ε : ℝ, 0 < ε → ∃ S : Set X, MeasurableSet S ∧ μ S < ENNReal.ofReal ε ∧
      ∀ᵐ x ∂μ, (1 : ℝ) ≤ limsup (fun N : ℕ ↦ seqAvg T S N x) atTop)
    {ε' : ℝ} (hε'_pos : 0 < ε') :
    ∃ a : ↥(jrSubspace μ ε'),
      (∀ k j M : ℕ, a ∈ jrWindow T ε' (fun v ↦ 1 - ((k : ℝ) + 1)⁻¹ < v) j M) ∧
      (∀ k j M : ℕ, a ∈ jrWindow T ε' (fun v ↦ v < ((k : ℝ) + 1)⁻¹) j M) := by
  have : CompleteSpace ↥(jrSubspace μ ε') := jrSubspace_completeSpace μ ε'
  have : Nonempty ↥(jrSubspace μ ε') :=
    ⟨⟨maMk μ ∅ MeasurableSet.empty, maMk_mem_jrSubspace hε'_pos.le MeasurableSet.empty (by simp)⟩⟩
  let fam : ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) → Set ↥(jrSubspace μ ε') := Sum.elim
    (fun p ↦ jrWindow T ε' (fun v ↦ 1 - ((p.1 : ℝ) + 1)⁻¹ < v) p.2.1 p.2.2)
    (fun p ↦ jrWindow T ε' (fun v ↦ v < ((p.1 : ℝ) + 1)⁻¹) p.2.1 p.2.2)
  have hopen : ∀ i, IsOpen (fam i) := fun i ↦ by
    cases i with
    | inl p => exact jrWindow_isOpen hT ε' (fun v ↦ 1 - ((p.1 : ℝ) + 1)⁻¹ < v) p.2.1 p.2.2
    | inr p => exact jrWindow_isOpen hT ε' (fun v ↦ v < ((p.1 : ℝ) + 1)⁻¹) p.2.1 p.2.2
  have hd : ∀ i, Dense (fam i) := fun i ↦ by
    cases i with
    | inl p => exact jrWindow_upper_dense hT hsweep hε'_pos p.1 p.2.1 p.2.2
    | inr p => exact jrWindow_lower_dense hT hsweep hε'_pos p.1 p.2.1 p.2.2
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen hopen hd).nonempty
  exact ⟨a, fun k j M ↦ Set.mem_iInter.mp ha (Sum.inl (k, j, M)),
    fun k j M ↦ Set.mem_iInter.mp ha (Sum.inr (k, j, M))⟩

/-- **Del Junco--Rosenblatt Baire-category oscillation upgrade** (general form): on any atomless
probability space $(X, \mu)$, if $(T_n)_{n \in \mathbb{N}}$ is a sequence of measure-preserving
maps that is $1$-sweeping out, then for every $\varepsilon > 0$ there exists a measurable set
$E \subseteq X$ with $\mu(E) < \varepsilon$ such that
$\limsup_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \mathbf{1}_E(T_k x) = 1$ and
$\liminf_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \mathbf{1}_E(T_k x) = 0$
for $\mu$-almost every $x \in X$. -/
theorem exists_ae_limsup_one_liminf_zero_of_oneSweepingOut
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MeasureTheory.IsAtomless μ] {T : ℕ → X → X} (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hsweep : ∀ ε : ℝ, 0 < ε → ∃ S : Set X, MeasurableSet S ∧ μ S < ENNReal.ofReal ε ∧
      ∀ᵐ x ∂μ, (1 : ℝ) ≤ limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, S.indicator 1 (T k x)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
      (∀ᵐ x ∂μ, limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, E.indicator 1 (T k x)) atTop = 1) ∧
      (∀ᵐ x ∂μ, liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, E.indicator 1 (T k x)) atTop = 0) := by
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨a, haU, haV⟩ := exists_jrSubspace_oscillating hT hsweep hε'_pos
  let E : Set X := maRep a.1
  have hEm : MeasurableSet E := maRep_measurableSet a.1
  have hEμ : μ E < ENNReal.ofReal ε :=
    (measure_maRep_le hε'_pos.le a.2).trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hε'_lt)
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlimsup_one : ∀ᵐ x ∂μ, limsup (fun N ↦ seqAvg T E N x) atTop = 1 := by
    have hper_k : ∀ k : ℕ, ∀ᵐ x ∂μ, 1 - ((k : ℝ) + 1)⁻¹ ≤ limsup (fun N ↦ seqAvg T E N x) atTop :=
      fun k ↦ (jr_tail_one_of_super (fun n ↦ (hT n).measurable) hEm measurableSet_Ioi
        (fun M j ↦ haU k j M)).mono fun x hx ↦ le_limsup_of_frequently_le
          (frequently_atTop.mpr fun M ↦ let ⟨N, hNM, hgt⟩ := hx M; ⟨N, hNM, hgt.le⟩)
          (seqAvg_bdd T E x).1
    filter_upwards [ae_all_iff.mpr hper_k] with x hx
    refine le_antisymm (limsup_le_of_le (seqAvg_bdd T E x).2.isCoboundedUnder_le
      (Eventually.of_forall fun N ↦ (seqAvg_bounds T E N x).2)) ?_
    have hlim1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 1)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_zero
    exact le_of_tendsto hlim1 (Eventually.of_forall hx)
  have hliminf_zero : ∀ᵐ x ∂μ, liminf (fun N ↦ seqAvg T E N x) atTop = 0 := by
    have hper_k : ∀ k : ℕ, ∀ᵐ x ∂μ, liminf (fun N ↦ seqAvg T E N x) atTop ≤ ((k : ℝ) + 1)⁻¹ :=
      fun k ↦ (jr_tail_one_of_super (fun n ↦ (hT n).measurable) hEm measurableSet_Iio
        (fun M j ↦ haV k j M)).mono fun x hx ↦ liminf_le_of_frequently_le
          (frequently_atTop.mpr fun M ↦ let ⟨N, hNM, hlt⟩ := hx M; ⟨N, hNM, hlt.le⟩)
          (seqAvg_bdd T E x).2
    filter_upwards [ae_all_iff.mpr hper_k] with x hx
    exact le_antisymm (ge_of_tendsto hinv_zero (Eventually.of_forall hx))
      (le_liminf_of_le (seqAvg_bdd T E x).1.isCoboundedUnder_ge
        (Eventually.of_forall fun N ↦ (seqAvg_bounds T E N x).1))
  exact ⟨E, hEm, hEμ, hlimsup_one, hliminf_zero⟩

/-- **Del Junco--Rosenblatt oscillation dichotomy**: if `s : ℕ → ℝ` is strong sweeping out, then
for any atomless aperiodic probability-preserving $\mathbb{R}$-flow $(X, \mu, +ᵥ)$ and any
$\varepsilon > 0$, there exists a measurable set $E \subseteq X$ with $\mu(E) < \varepsilon$ such
that $\limsup_{N \to \infty} A_N^{(s)}(\mathbf{1}_E)(x) = 1$ and
$\liminf_{N \to \infty} A_N^{(s)}(\mathbf{1}_E)(x) = 0$ $\mu$-almost everywhere. -/
theorem exists_ae_limsup_one_liminf_zero_of_isStrongSweepingOut
    {s : ℕ → ℝ} (hs : IsStrongSweepingOut.{u} s)
    {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MeasureTheory.IsAtomless μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    (haper : μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ μ E < ENNReal.ofReal ε ∧
      (∀ᵐ x ∂μ, limsup (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop = 1) ∧
      (∀ᵐ x ∂μ, liminf (fun N ↦ flowSubseqAverage s (E.indicator 1) N x) atTop = 0) := by
  have hT : ∀ k, MeasurePreserving (fun x : X ↦ s k +ᵥ x) μ μ :=
    fun k ↦ vadd_measurePreserving μ (s k)
  simpa only [flowSubseqAverage_def] using
    exists_ae_limsup_one_liminf_zero_of_oneSweepingOut hT
      (by simpa only [flowSubseqAverage_def] using hs μ haper) hε

end DelJuncoRosenblatt

/-! ### 5. Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- The constant zero sequence `0 : ℕ → ℝ` is universally $L^p$-good for flows for every
$p \in [0, \infty]$. -/
theorem isFlowUniversallyGood_zero (p : ENNReal) : IsFlowUniversallyGood.{u} p 0 := by
  intro X _ _ _ _ _ _ _ _ f _
  refine Eventually.of_forall fun x ↦ ⟨f x, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [flowSubseqAverage_def, inv_mul_cancel_left₀ hN0]

/-- Sharpness witness: the constant zero sequence `0 : ℕ → ℝ` is not $\delta$-sweeping out for any
$\delta > 0$. -/
theorem not_isDeltaSweepingOut_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsDeltaSweepingOut.{u} δ 0 := fun hs ↦
  not_isFlowUniversallyGood_of_isDeltaSweepingOut hδ hs 1 (isFlowUniversallyGood_zero 1)

/-- The constant zero sequence `0 : ℕ → ℝ` is not strong sweeping out. -/
theorem not_isStrongSweepingOut_zero : ¬ IsStrongSweepingOut.{u} 0 :=
  not_isDeltaSweepingOut_zero one_pos

/-- The constant zero sequence `0 : ℕ → ℝ` is not universally $L^p$-bad for flows for any
$p \in [0, \infty]$. -/
theorem not_isFlowUniversallyBad_zero (p : ENNReal) : ¬ IsFlowUniversallyBad.{u} p 0 := by
  intro hbad
  have : VAddInvariantMeasure ℝ IrrationalTorus.{u} irrationalTorusMeasure.{u} :=
    irrationalTorus_vaddInvariant
  obtain ⟨f, hf, hdiv⟩ := hbad irrationalTorusMeasure.{u} irrationalTorus_aperiodic
  have hconv := isFlowUniversallyGood_zero.{u} p irrationalTorusMeasure.{u}
    irrationalTorus_aperiodic f hf
  obtain ⟨x, hx⟩ := (hdiv.and hconv).exists
  exact hx.1 hx.2

end Witnesses

end PaperLib.Dynamics
