module

public import PaperLib.Optimization.GameTheory.DiscontinuousGame
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Semicontinuous Regularizations, Portmanteau Weak Semicontinuity, and Opponent Slices

This module formalizes lower semicontinuous regularizations, Baire infimal-convolution
approximations of bounded lower semicontinuous functions, the Portmanteau integral
semicontinuity theorem on pseudo-metrizable Borel spaces (Billingsley 1999), and opponent-slice
carriers, homeomorphisms, Fubini Dirac representations, and Borel-measurable discontinuity sets
for strategic-form games (Allison & Lepore 2014) under standard Lean axioms.

## Main declarations

- `GameTheory.lscRegularization`, `GameTheory.baireInfConv`: lower semicontinuous regularization
  $x \mapsto \liminf_{y \to x} f(y)$ and Baire infimal-convolution approximation
  $x \mapsto \inf_y (g(y) + k\,d(x, y))$.
- `GameTheory.lowerSemicontinuous_integral_of_lowerSemicontinuous`,
  `GameTheory.upperSemicontinuous_integral_of_upperSemicontinuous`: Portmanteau weak
  semicontinuity of $\mu \mapsto \int g\,\mathrm{d}\mu$ for bounded semicontinuous functions on
  pseudo-metrizable Borel spaces.
- `GameTheory.opponentSpace`, `GameTheory.opponentProfile`, `GameTheory.combineStrategy`,
  `GameTheory.combineStrategyHomeomorph`, `GameTheory.opponentMixedMeasure`: opponent-slice
  strategy spaces, coordinate replacement maps, homeomorphisms, and opponent product measures.
- `GameTheory.mixedExtension_update_diracProba_eq_integral`,
  `GameTheory.exists_pure_ge_mixedExtension`: opponent-slice integral representation of pure
  deviations and existence of a pure strategy matching a mixed profile's payoff.
- `GameTheory.measurableSet_setOf_not_continuousAt`, `GameTheory.sliceDiscontinuitySet`,
  `GameTheory.isGδ_compl_sliceDiscontinuitySet`,
  `GameTheory.measurableSet_sliceDiscontinuitySet`: $G_\delta$ continuity slices and Borel
  measurability of opponent-slice discontinuity sets $D_i(x_i)$.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GameTheory

section LSCRegularization
variable {α : Type*} [TopologicalSpace α]

/-- Lower semicontinuous regularization (lower envelope) $\underline{f}(x) = \liminf_{y \to x} f(y)$
of a real-valued function $f : \alpha \to \mathbb{R}$ along the neighborhood filter
$\mathcal{N}(x)$. -/
noncomputable def lscRegularization (f : α → ℝ) (x : α) : ℝ :=
  Filter.liminf f (𝓝 x)

/-- Definitional unfolding of `lscRegularization`. -/
theorem lscRegularization_def (f : α → ℝ) (x : α) :
    lscRegularization f x = Filter.liminf f (𝓝 x) := (rfl)

/-- Supremum-of-eventual-lower-bounds representation of `lscRegularization`. -/
theorem lscRegularization_eq_sSup (f : α → ℝ) (x : α) :
    lscRegularization f x = sSup {a : ℝ | ∀ᶠ y in 𝓝 x, a ≤ f y} := (rfl)

private lemma bddAbove_eventualLowerBounds (f : α → ℝ) (x : α) :
    BddAbove {a : ℝ | ∀ᶠ y in 𝓝 x, a ≤ f y} :=
  ⟨f x, fun _ ha ↦ ha.self_of_nhds⟩

/-- For a bounded-below function $f$, $\underline{f}(x) \le f(x)$ at every point $x$. -/
theorem lscRegularization_le_self {f : α → ℝ} (hbdd : ∃ m : ℝ, ∀ y, m ≤ f y) (x : α) :
    lscRegularization f x ≤ f x := by
  obtain ⟨m, hm⟩ := hbdd
  exact csSup_le ⟨m, Eventually.of_forall hm⟩ fun _ ha ↦ ha.self_of_nhds

/-- A global lower bound $m \le f(y)$ transfers to $m \le \underline{f}(x)$. -/
theorem le_lscRegularization {f : α → ℝ} {m : ℝ} (hm : ∀ y, m ≤ f y) (x : α) :
    m ≤ lscRegularization f x :=
  le_csSup (bddAbove_eventualLowerBounds f x) (Eventually.of_forall hm)

/-- Uniform absolute bound $|\underline{f}(x)| \le M$ from $|f(y)| \le M$. -/
theorem abs_lscRegularization_le {f : α → ℝ} {M : ℝ} (hbdd : ∀ y, |f y| ≤ M) (x : α) :
    |lscRegularization f x| ≤ M :=
  abs_le.mpr ⟨le_lscRegularization (fun y ↦ neg_le_of_abs_le (hbdd y)) x,
    (lscRegularization_le_self ⟨-M, fun y ↦ neg_le_of_abs_le (hbdd y)⟩ x).trans
      (le_of_abs_le (hbdd x))⟩

/-- Pointwise monotonicity of `lscRegularization` for bounded-below functions. -/
theorem lscRegularization_mono {f g : α → ℝ} (hbdd : ∃ m : ℝ, ∀ y, m ≤ f y)
    (hfg : ∀ y, f y ≤ g y) (x : α) : lscRegularization f x ≤ lscRegularization g x := by
  obtain ⟨m, hm⟩ := hbdd
  exact csSup_le_csSup (bddAbove_eventualLowerBounds g x) ⟨m, Eventually.of_forall hm⟩
    fun _ ha ↦ ha.mono fun y hy ↦ hy.trans (hfg y)

/-- `lscRegularization` agrees with $f$ at every point where $f$ is lower semicontinuous. -/
theorem lscRegularization_eq_self_of_lowerSemicontinuousAt {f : α → ℝ} {x : α}
    (hf : LowerSemicontinuousAt f x) : lscRegularization f x = f x := by
  have hne : ({a : ℝ | ∀ᶠ y in 𝓝 x, a ≤ f y}).Nonempty :=
    ⟨f x - 1, (hf (f x - 1) (by linarith)).mono fun _ hy ↦ hy.le⟩
  refine le_antisymm (csSup_le hne fun _ ha ↦ ha.self_of_nhds) ?_
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  exact le_csSup (bddAbove_eventualLowerBounds f x) ((hf r hr).mono fun _ hy ↦ hy.le)

/-- `lscRegularization` agrees with $f$ at every continuity point of $f$. -/
theorem lscRegularization_eq_self_of_continuousAt {f : α → ℝ} {x : α} (hf : ContinuousAt f x) :
    lscRegularization f x = f x :=
  lscRegularization_eq_self_of_lowerSemicontinuousAt hf.lowerSemicontinuousAt

/-- The lower semicontinuous regularization of any bounded-below function is lower
semicontinuous. -/
theorem lowerSemicontinuous_lscRegularization {f : α → ℝ} (hbdd : ∃ m : ℝ, ∀ y, m ≤ f y) :
    LowerSemicontinuous (lscRegularization f) := by
  obtain ⟨m, hm⟩ := hbdd
  intro x r hr
  obtain ⟨a, ha, hra⟩ := exists_lt_of_lt_csSup ⟨m, Eventually.of_forall hm⟩ hr
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp ha
  refine eventually_nhds_iff.mpr ⟨U, fun y hyU ↦ hra.trans_le ?_, hU_open, hxU⟩
  exact le_csSup (bddAbove_eventualLowerBounds f y)
    (eventually_nhds_iff.mpr ⟨U, hU_sub, hU_open, hyU⟩)

/-- The lower semicontinuous regularization of a bounded-below function on a Borel-measurable
topological space is measurable. -/
theorem measurable_lscRegularization [MeasurableSpace α] [OpensMeasurableSpace α] {f : α → ℝ}
    (hbdd : ∃ m : ℝ, ∀ y, m ≤ f y) : Measurable (lscRegularization f) :=
  (lowerSemicontinuous_lscRegularization hbdd).measurable

end LSCRegularization

section BaireAndPortmanteau

/-- Baire / Moreau–Yosida infimal-convolution approximation
$g_k(x) = \inf_{y \in \alpha} (g(y) + k\,\mathrm{dist}(x, y))$ of $g : \alpha \to \mathbb{R}$. -/
noncomputable def baireInfConv {α : Type*} [PseudoMetricSpace α] (g : α → ℝ) (k : ℕ) (x : α) : ℝ :=
  ⨅ y : α, (g y + (k : ℝ) * dist x y)

/-- Definitional unfolding of `baireInfConv`. -/
theorem baireInfConv_def {α : Type*} [PseudoMetricSpace α] (g : α → ℝ) (k : ℕ) (x : α) :
    baireInfConv g k x = ⨅ y : α, (g y + (k : ℝ) * dist x y) := (rfl)

private lemma bddBelow_baireInfConv {α : Type*} [PseudoMetricSpace α] {g : α → ℝ} {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) (k : ℕ) (x : α) :
    BddBelow (Set.range fun y : α ↦ g y + (k : ℝ) * dist x y) :=
  ⟨-M, by
    rintro _ ⟨y, rfl⟩
    have h1 := neg_le_of_abs_le (hbdd y)
    have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith⟩

/-- Each Baire infimal-convolution approximant lies pointwise below $g$. -/
theorem baireInfConv_le_self {α : Type*} [PseudoMetricSpace α] {g : α → ℝ} {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) (k : ℕ) (x : α) : baireInfConv g k x ≤ g x :=
  (ciInf_le (bddBelow_baireInfConv hbdd k x) x).trans_eq (by simp)

/-- Uniform lower bound $-M \le g_k(x)$ when $|g(y)| \le M$ on a nonempty pseudometric space. -/
theorem neg_le_baireInfConv {α : Type*} [PseudoMetricSpace α] [Nonempty α] {g : α → ℝ} {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) (k : ℕ) (x : α) : -M ≤ baireInfConv g k x :=
  le_ciInf fun y ↦ by
    have h1 := neg_le_of_abs_le (hbdd y)
    have h2 : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
    linarith

/-- Uniform absolute bound $|g_k(x)| \le M$ when $|g(y)| \le M$ on a nonempty pseudometric
space. -/
theorem abs_baireInfConv_le {α : Type*} [PseudoMetricSpace α] [Nonempty α] {g : α → ℝ} {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) (k : ℕ) (x : α) : |baireInfConv g k x| ≤ M :=
  abs_le.mpr ⟨neg_le_baireInfConv hbdd k x,
    (baireInfConv_le_self hbdd k x).trans (le_of_abs_le (hbdd x))⟩

/-- Monotonicity of `baireInfConv g k x` in the penalty parameter $k \in \mathbb{N}$. -/
theorem baireInfConv_mono_nat {α : Type*} [PseudoMetricSpace α] [Nonempty α] {g : α → ℝ} {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : α) :
    baireInfConv g k₁ x ≤ baireInfConv g k₂ x :=
  le_ciInf fun y ↦ (ciInf_le (bddBelow_baireInfConv hbdd k₁ x) y).trans <| by
    gcongr

/-- The $k$-th Baire infimal convolution of a bounded function is $k$-Lipschitz. -/
theorem lipschitzWith_baireInfConv {α : Type*} [PseudoMetricSpace α] [Nonempty α] {g : α → ℝ}
    {M : ℝ} (hbdd : ∀ y, |g y| ≤ M) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (baireInfConv g k) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, NNReal.coe_natCast, abs_sub_le_iff]
  have haux : ∀ a b : α, baireInfConv g k a - baireInfConv g k b ≤ (k : ℝ) * dist a b := by
    intro a b
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    rw [sub_le_iff_le_add]
    refine (ciInf_le (bddBelow_baireInfConv hbdd k a) y).trans ?_
    have htri : (k : ℝ) * dist a y ≤ (k : ℝ) * (dist a b + dist b y) :=
      mul_le_mul_of_nonneg_left (dist_triangle a b y) (Nat.cast_nonneg k)
    linarith
  exact ⟨haux x₁ x₂, dist_comm x₁ x₂ ▸ haux x₂ x₁⟩

/-- Continuity of `baireInfConv g k` for bounded $g$. -/
theorem continuous_baireInfConv {α : Type*} [PseudoMetricSpace α] [Nonempty α] {g : α → ℝ} {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) (k : ℕ) : Continuous (baireInfConv g k) :=
  (lipschitzWith_baireInfConv hbdd k).continuous

/-- **Baire's approximation theorem**: for a bounded lower semicontinuous function $g$ on a
nonempty pseudometric space, `baireInfConv g k x` converges pointwise to $g(x)$ as
$k \to \infty$. -/
theorem tendsto_baireInfConv {α : Type*} [PseudoMetricSpace α] [Nonempty α] {g : α → ℝ} {M : ℝ}
    (hg : LowerSemicontinuous g) (hbdd : ∀ y, |g y| ≤ M) (x : α) :
    Tendsto (fun k ↦ baireInfConv g k x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hg x (g x - ε / 2) (by linarith))
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * M) / δ)
  have hKδ : 2 * M < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
  refine ⟨K, fun k hk ↦ ?_⟩
  have hle : baireInfConv g k x ≤ g x := baireInfConv_le_self hbdd k x
  have hge : g x - ε / 2 ≤ baireInfConv g k x := by
    refine le_ciInf fun y ↦ ?_
    by_cases hdist : dist y x < δ
    · have hy : g x - ε / 2 < g y := hball hdist
      have hpos : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) dist_nonneg
      linarith
    · push Not at hdist
      rw [dist_comm] at hdist
      have h1 : (K : ℝ) * δ ≤ (k : ℝ) * dist x y := by
        calc (K : ℝ) * δ ≤ (k : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ.le
          _ ≤ (k : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg k)
      linarith [neg_le_of_abs_le (hbdd y), le_of_abs_le (hbdd x)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Portmanteau integral lower semicontinuity theorem** (Billingsley 1999): on a
pseudo-metrizable Borel space $\alpha$, integrating a bounded lower semicontinuous function
$g : \alpha \to \mathbb{R}$ defines a lower semicontinuous functional on $\mathcal{P}(\alpha)$
equipped with the topology of weak convergence. -/
theorem lowerSemicontinuous_integral_of_lowerSemicontinuous {α : Type*}
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {g : α → ℝ} {M : ℝ} (hg : LowerSemicontinuous g) (hbdd : ∀ x, |g x| ≤ M) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure α ↦ ∫ x, g x ∂(μ : Measure α)) := by
  intro μ₀ c hc
  have hne : Nonempty α := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hu := measure_univ (μ := (μ₀ : Measure α))
    rw [Set.univ_eq_empty_iff.mpr hemp, measure_empty] at hu
    exact zero_ne_one hu
  let _ : PseudoMetricSpace α := TopologicalSpace.pseudoMetrizableSpacePseudoMetric α
  let gk : ℕ → α →ᵇ ℝ := fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (baireInfConv g k) (continuous_baireInfConv hbdd k) M
    (fun x ↦ by simpa only [Real.norm_eq_abs] using abs_baireInfConv_le hbdd k x)
  have hconv : Tendsto (fun k ↦ ∫ x, gk k x ∂(μ₀ : Measure α)) atTop
      (𝓝 (∫ x, g x ∂(μ₀ : Measure α))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (gk k).continuous.measurable.aestronglyMeasurable) (integrable_const M)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        simpa only [gk, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs] using
          abs_baireInfConv_le hbdd k x)
      (Eventually.of_forall fun x ↦ tendsto_baireInfConv hg hbdd x)
  obtain ⟨k, hk⟩ := (hconv.eventually (Ioi_mem_nhds hc)).exists
  have hcont_k : Continuous (fun ν : ProbabilityMeasure α ↦ ∫ x, gk k x ∂(ν : Measure α)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (gk k)
  have hmem : ∀ᶠ (ν : ProbabilityMeasure α) in 𝓝 μ₀,
      c < ∫ x, gk k x ∂(ν : Measure α) :=
    (hcont_k.isOpen_preimage (Ioi c) isOpen_Ioi).mem_nhds hk
  refine hmem.mono fun ν hν ↦ ?_
  have hint_g : Integrable g (ν : Measure α) :=
    Integrable.of_bound hg.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbdd x)
  exact lt_of_lt_of_le hν (integral_mono ((gk k).integrable (ν : Measure α)) hint_g fun x ↦
    baireInfConv_le_self hbdd k x)

/-- **Portmanteau integral upper semicontinuity theorem**: on a pseudo-metrizable Borel space
$\alpha$, integrating a bounded upper semicontinuous function $g : \alpha \to \mathbb{R}$ defines
an upper semicontinuous functional on $\mathcal{P}(\alpha)$. -/
theorem upperSemicontinuous_integral_of_upperSemicontinuous {α : Type*}
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {g : α → ℝ} {M : ℝ} (hg : UpperSemicontinuous g) (hbdd : ∀ x, |g x| ≤ M) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure α ↦ ∫ x, g x ∂(μ : Measure α)) := by
  have hneg : LowerSemicontinuous (fun x ↦ -g x) := by
    intro x c hc
    dsimp only at hc ⊢
    have hlt_x : g x < -c := lt_neg.mp hc
    exact (hg x (-c) hlt_x).mono fun _ hy ↦ lt_neg_of_lt_neg hy
  have hbdd_neg : ∀ x, |-g x| ≤ M := fun x ↦ by simpa only [abs_neg] using hbdd x
  intro μ₀ c hc
  dsimp only at hc ⊢
  have hlt : -c < ∫ x, -g x ∂(μ₀ : Measure α) := by
    rw [integral_neg]
    exact neg_lt_neg hc
  refine (lowerSemicontinuous_integral_of_lowerSemicontinuous hneg hbdd_neg μ₀ (-c) hlt).mono ?_
  intro ν hν
  dsimp only at hν ⊢
  rw [integral_neg] at hν
  exact neg_lt_neg_iff.mp hν

end BaireAndPortmanteau

section OpponentSlice

/-- Product strategy space $\prod_{j \ne i} S_j$ of all players other than player $i$. -/
abbrev opponentSpace {ι : Type*} (S : ι → Type*) (i : ι) : Type _ :=
  ∀ j : {j : ι // j ≠ i}, S j.1

/-- Restriction $x_{-i} \in \prod_{j \ne i} S_j$ of a strategy profile $x \in \prod_j S_j$ to
player $i$'s opponents. -/
def opponentProfile {ι : Type*} {S : ι → Type*} (i : ι) (x : ∀ j, S j) : opponentSpace S i :=
  fun j ↦ x j.1

/-- Definitional unfolding of `opponentProfile`. -/
theorem opponentProfile_def {ι : Type*} {S : ι → Type*} (i : ι) (x : ∀ j, S j) :
    opponentProfile i x = fun (j : {j : ι // j ≠ i}) ↦ x j.1 := (rfl)

@[simp, grind =]
theorem opponentProfile_apply {ι : Type*} {S : ι → Type*} (i : ι) (x : ∀ j, S j)
    (j : {j : ι // j ≠ i}) : opponentProfile i x j = x j.1 := (rfl)

/-- Joint strategy profile $(x_i, x_{-i}) \in \prod_j S_j$ combining player $i$'s strategy
$x_i \in S_i$ with an opponent profile $x_{-i} \in \prod_{j \ne i} S_j$. -/
def combineStrategy {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x_i : S i) (x_neg : opponentSpace S i) : ∀ j, S j :=
  fun j ↦ if h : j = i then h ▸ x_i else x_neg ⟨j, h⟩

/-- Definitional unfolding of `combineStrategy`. -/
theorem combineStrategy_def {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x_i : S i) (x_neg : opponentSpace S i) :
    combineStrategy i x_i x_neg = fun j ↦ if h : j = i then h ▸ x_i else x_neg ⟨j, h⟩ := (rfl)

@[simp, grind =]
theorem combineStrategy_self {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x_i : S i) (x_neg : opponentSpace S i) :
    combineStrategy i x_i x_neg i = x_i := by
  simp [combineStrategy_def]

@[simp, grind =]
theorem combineStrategy_of_ne {ι : Type*} [DecidableEq ι] {S : ι → Type*} {i j : ι}
    (hji : j ≠ i) (x_i : S i) (x_neg : opponentSpace S i) :
    combineStrategy i x_i x_neg j = x_neg ⟨j, hji⟩ := by
  simp [combineStrategy_def, hji]

@[simp]
theorem update_combineStrategy {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x_i y_i : S i) (x_neg : opponentSpace S i) :
    Function.update (combineStrategy i x_i x_neg) i y_i = combineStrategy i y_i x_neg := by
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

@[simp]
theorem opponentProfile_combineStrategy {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x_i : S i) (x_neg : opponentSpace S i) :
    opponentProfile i (combineStrategy i x_i x_neg) = x_neg := by
  funext j
  exact combineStrategy_of_ne j.2 x_i x_neg

@[simp]
theorem opponentProfile_update_self {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x : ∀ j, S j) (y_i : S i) :
    opponentProfile i (Function.update x i y_i) = opponentProfile i x := by
  funext j
  exact Function.update_of_ne j.2 y_i x

/-- Combining $y_i$ with `opponentProfile i x` coincides with `Function.update x i y_i`. -/
theorem combineStrategy_opponentProfile {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x : ∀ j, S j) (y_i : S i) :
    combineStrategy i y_i (opponentProfile i x) = Function.update x i y_i := by
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

@[simp]
theorem combineStrategy_self_opponentProfile {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι)
    (x : ∀ j, S j) :
    combineStrategy i (x i) (opponentProfile i x) = x := by
  rw [combineStrategy_opponentProfile, Function.update_eq_self]

/-- Joint continuity of `combineStrategy` on $S_i \times \prod_{j \ne i} S_j$. -/
theorem continuous_combineStrategy {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (i : ι) :
    Continuous (fun p : S i × opponentSpace S i ↦ combineStrategy i p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · exact continuous_fst.congr fun p ↦ (combineStrategy_self j p.1 p.2).symm
  · exact ((continuous_apply (⟨j, hji⟩ : {k : ι // k ≠ i})).comp continuous_snd).congr
      fun p ↦ (combineStrategy_of_ne hji p.1 p.2).symm

/-- Continuity of $x_{-i} \mapsto (x_i, x_{-i})$ for fixed $x_i \in S_i$. -/
theorem continuous_combineStrategy_right {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (i : ι) (x_i : S i) :
    Continuous (combineStrategy i x_i) :=
  (continuous_combineStrategy i).comp (continuous_const.prodMk continuous_id)

/-- Continuity of $x_i \mapsto (x_i, x_{-i})$ for fixed $x_{-i} \in \prod_{j \ne i} S_j$. -/
theorem continuous_combineStrategy_left {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (i : ι) (x_neg : opponentSpace S i) :
    Continuous (fun x_i : S i ↦ combineStrategy i x_i x_neg) :=
  (continuous_combineStrategy i).comp (continuous_id.prodMk continuous_const)

/-- Continuity of the opponent-slice projection $x \mapsto x_{-i}$. -/
theorem continuous_opponentProfile {ι : Type*} {S : ι → Type*} [∀ j, TopologicalSpace (S j)]
    (i : ι) : Continuous (opponentProfile (S := S) i) :=
  continuous_pi fun j ↦ continuous_apply j.1

/-- Canonical homeomorphism $S_i \times \prod_{j \ne i} S_j \simeq_{\mathrm{top}} \prod_j S_j$
induced by `combineStrategy`. -/
def combineStrategyHomeomorph {ι : Type*} [DecidableEq ι] (S : ι → Type*)
    [∀ j, TopologicalSpace (S j)] (i : ι) :
    S i × opponentSpace S i ≃ₜ (∀ j, S j) where
  toFun p := combineStrategy i p.1 p.2
  invFun x := (x i, opponentProfile i x)
  left_inv p := Prod.ext (combineStrategy_self i p.1 p.2)
    (opponentProfile_combineStrategy i p.1 p.2)
  right_inv x := combineStrategy_self_opponentProfile i x
  continuous_toFun := continuous_combineStrategy i
  continuous_invFun := (continuous_apply i).prodMk (continuous_opponentProfile i)

@[simp]
theorem combineStrategyHomeomorph_apply {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (i : ι) (p : S i × opponentSpace S i) :
    combineStrategyHomeomorph S i p = combineStrategy i p.1 p.2 := (rfl)

@[simp]
theorem combineStrategyHomeomorph_symm_apply {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (i : ι) (x : ∀ j, S j) :
    (combineStrategyHomeomorph S i).symm x = (x i, opponentProfile i x) := (rfl)

private def combineStrategyMeasurableEquiv {ι : Type*} [DecidableEq ι] (S : ι → Type*)
    [∀ j, MeasurableSpace (S j)] (i : ι) :
    S i × opponentSpace S i ≃ᵐ (∀ j, S j) where
  toFun p := combineStrategy i p.1 p.2
  invFun x := (x i, opponentProfile i x)
  left_inv p := Prod.ext (combineStrategy_self i p.1 p.2)
    (opponentProfile_combineStrategy i p.1 p.2)
  right_inv x := combineStrategy_self_opponentProfile i x
  measurable_toFun := by
    refine Measurable.of_eval fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · have heq : (fun p : S j × opponentSpace S j ↦ combineStrategy j p.1 p.2 j) = Prod.fst :=
        funext fun p ↦ combineStrategy_self j p.1 p.2
      change Measurable (fun p : S j × opponentSpace S j ↦ combineStrategy j p.1 p.2 j)
      rw [heq]
      exact measurable_fst
    · have heq : (fun p : S i × opponentSpace S i ↦ combineStrategy i p.1 p.2 j) =
          (fun x_neg : opponentSpace S i ↦ x_neg ⟨j, hji⟩) ∘ Prod.snd :=
        funext fun p ↦ combineStrategy_of_ne hji p.1 p.2
      change Measurable (fun p : S i × opponentSpace S i ↦ combineStrategy i p.1 p.2 j)
      rw [heq]
      exact (measurable_pi_apply (⟨j, hji⟩ : {k : ι // k ≠ i})).comp measurable_snd
  measurable_invFun := (measurable_pi_apply i).prodMk
    (Measurable.of_eval fun (j : {j : ι // j ≠ i}) ↦ measurable_pi_apply j.1)

/-- Product probability measure
$\mu_{-i} = \bigotimes_{j \ne i} \mu_j \in \mathcal{P}(\prod_{j \ne i} S_j)$
representing opponents' mixed strategies. -/
noncomputable def opponentMixedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (i : ι) (μ : ∀ j, ProbabilityMeasure (S j)) :
    ProbabilityMeasure (opponentSpace S i) :=
  ProbabilityMeasure.pi (fun j : {j : ι // j ≠ i} ↦ μ j.1)

/-- Definitional unfolding of `opponentMixedMeasure`. -/
theorem opponentMixedMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (i : ι) (μ : ∀ j, ProbabilityMeasure (S j)) :
    opponentMixedMeasure i μ = ProbabilityMeasure.pi (fun j : {j : ι // j ≠ i} ↦ μ j.1) := (rfl)

@[simp]
theorem opponentMixedMeasure_update_self {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, MeasurableSpace (S j)] (i : ι) (μ : ∀ j, ProbabilityMeasure (S j))
    (ν : ProbabilityMeasure (S i)) :
    opponentMixedMeasure i (Function.update μ i ν) = opponentMixedMeasure i μ := by
  simp only [opponentMixedMeasure_def]
  congr 1
  funext j
  exact Function.update_of_ne j.2 ν μ

/-- Weak continuity of the opponent product-measure map $\mu \mapsto \mu_{-i}$ on separable
pseudo-metrizable Borel spaces. -/
theorem continuous_opponentMixedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, OpensMeasurableSpace (S j)] (i : ι) :
    Continuous (opponentMixedMeasure (S := S) i) :=
  ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun (j : {j : ι // j ≠ i}) ↦ continuous_apply j.1)

private lemma measurePreserving_combineStrategyMeasurableEquiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ j, MeasurableSpace (S j)] (i : ι)
    (μ : ∀ j, ProbabilityMeasure (S j)) (ν : ProbabilityMeasure (S i)) :
    MeasurePreserving (combineStrategyMeasurableEquiv S i)
      ((ν : Measure (S i)).prod (opponentMixedMeasure i μ : Measure (opponentSpace S i)))
      (Measure.pi fun j ↦ (Function.update μ i ν j : Measure (S j))) := by
  let e := combineStrategyMeasurableEquiv S i
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s = s i ×ˢ Set.univ.pi (fun j : {j // j ≠ i} ↦ s j.1) := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨combineStrategy_self i y z ▸ h i,
      fun j ↦ combineStrategy_of_ne j.2 y z ▸ h j.1⟩, fun ⟨hy, hz⟩ j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · change combineStrategy j y z j ∈ s j
      rwa [combineStrategy_self]
    · change combineStrategy i y z j ∈ s j
      rw [combineStrategy_of_ne hji]
      exact hz ⟨j, hji⟩
  rw [e.map_apply, hpre, Measure.prod_prod, opponentMixedMeasure_def,
    ProbabilityMeasure.toMeasure_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_bij (fun (j : {j // j ≠ i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ by simp [j.2]

private lemma dirac_prod_eq_map_opponent {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (y : α) (ρ : Measure β) [SFinite ρ] : (Measure.dirac y).prod ρ = ρ.map (Prod.mk y) := by
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

/-- **Opponent-slice integral representation of a pure deviation**: player $i$'s expected payoff
from pure strategy $x_i \in S_i$ against $\mu$ equals
$\int u_i(x_i, x_{-i})\,\mathrm{d}\mu_{-i}(x_{-i})$. -/
theorem mixedExtension_update_diracProba_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι}
    (hmeas : Measurable (u i)) (μ : ∀ j, ProbabilityMeasure (S j)) (x_i : S i) :
    mixedExtension u i (Function.update μ i (diracProba x_i)) =
      ∫ x_neg, u i (combineStrategy i x_i x_neg)
        ∂(opponentMixedMeasure i μ : Measure (opponentSpace S i)) := by
  let ρ : Measure (opponentSpace S i) :=
    (opponentMixedMeasure i μ : Measure (opponentSpace S i))
  let e := combineStrategyMeasurableEquiv S i
  have hmp := measurePreserving_combineStrategyMeasurableEquiv i μ (diracProba x_i)
  rw [mixedExtension_def, ProbabilityMeasure.toMeasure_pi, ← hmp.integral_comp' (u i)]
  change ∫ p, u i (e p) ∂((Measure.dirac x_i).prod ρ) = ∫ x_neg, u i (e (x_i, x_neg)) ∂ρ
  rw [dirac_prod_eq_map_opponent x_i ρ]
  exact integral_map measurable_prodMk_left.aemeasurable
    (hmeas.stronglyMeasurable.comp_measurable e.measurable).aestronglyMeasurable

/-- **Existence of a pure strategy matching a mixed profile's payoff**: for any bounded measurable
payoff $u_i$ and mixed profile $\mu$, some pure strategy $x_i \in S_i$ achieves at least player
$i$'s mixed payoff $U_i(\mu)$. -/
theorem exists_pure_ge_mixedExtension {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, MeasurableSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} {M : ℝ}
    (hmeas : Measurable (u i)) (hbdd : ∀ x, |u i x| ≤ M) (μ : ∀ j, ProbabilityMeasure (S j)) :
    ∃ x_i : S i, mixedExtension u i μ ≤
      mixedExtension u i (Function.update μ i (diracProba x_i)) := by
  have hint_joint : Integrable (u i)
      (ProbabilityMeasure.pi (Function.update μ i (μ i)) : Measure (∀ j, S j)) :=
    integrable_of_bound_mixedExtension hmeas hbdd _
  have heq : mixedExtension u i μ =
      ∫ y, mixedExtension u i (Function.update μ i (diracProba y)) ∂(μ i : Measure (S i)) := by
    conv_lhs => rw [← Function.update_eq_self i μ]
    exact mixedExtension_update_eq_integral hmeas μ (μ i) hint_joint
  have hmeas_pure : StronglyMeasurable
      (fun y : S i ↦ mixedExtension u i (Function.update μ i (diracProba y))) := by
    simp_rw [mixedExtension_update_diracProba_eq_integral hmeas μ]
    exact (hmeas.stronglyMeasurable.comp_measurable
      (combineStrategyMeasurableEquiv S i).measurable).integral_prod_right'
  have hint_pure : Integrable
      (fun y : S i ↦ mixedExtension u i (Function.update μ i (diracProba y)))
      (μ i : Measure (S i)) :=
    Integrable.of_bound hmeas_pure.aestronglyMeasurable M (Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using abs_mixedExtension_le hbdd _)
  obtain ⟨x_i, hx_i⟩ := exists_integral_le hint_pure
  exact ⟨x_i, heq.trans_le hx_i⟩

/-- The set of discontinuity points of any function from a Borel-measurable topological space into
a pseudo-emetrizable space is Borel measurable (an $F_\sigma$ set). -/
theorem measurableSet_setOf_not_continuousAt {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [PseudoEMetricSpace β] (f : α → β) :
    MeasurableSet {x : α | ¬ ContinuousAt f x} :=
  (measurableSet_of_continuousAt f).compl

/-- Opponent-slice discontinuity set $D_i(x_i) \subseteq \prod_{j \ne i} S_j$ consisting of all
opponent profiles $x_{-i}$ at which $y_{-i} \mapsto u_i(x_i, y_{-i})$ is not continuous
(Allison & Lepore 2014). -/
def sliceDiscontinuitySet {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (u : ι → (∀ j, S j) → ℝ) (i : ι) (x_i : S i) :
    Set (opponentSpace S i) :=
  {x_neg | ¬ ContinuousAt (fun y_neg ↦ u i (combineStrategy i x_i y_neg)) x_neg}

/-- Definitional unfolding of `sliceDiscontinuitySet`. -/
theorem sliceDiscontinuitySet_def {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (u : ι → (∀ j, S j) → ℝ) (i : ι) (x_i : S i) :
    sliceDiscontinuitySet u i x_i =
      {x_neg | ¬ ContinuousAt (fun y_neg ↦ u i (combineStrategy i x_i y_neg)) x_neg} := (rfl)

@[simp, grind =]
theorem mem_sliceDiscontinuitySet_iff {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} {x_i : S i}
    {x_neg : opponentSpace S i} :
    x_neg ∈ sliceDiscontinuitySet u i x_i ↔
      ¬ ContinuousAt (fun y_neg ↦ u i (combineStrategy i x_i y_neg)) x_neg := (Iff.rfl)

theorem notMem_sliceDiscontinuitySet_iff {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} {x_i : S i}
    {x_neg : opponentSpace S i} :
    x_neg ∉ sliceDiscontinuitySet u i x_i ↔
      ContinuousAt (fun y_neg ↦ u i (combineStrategy i x_i y_neg)) x_neg :=
  Classical.not_not

/-- If $u_i$ is jointly continuous, every opponent-slice discontinuity set $D_i(x_i)$ is
empty. -/
theorem sliceDiscontinuitySet_eq_empty_of_continuous {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] {u : ι → (∀ j, S j) → ℝ} {i : ι} (hcont : Continuous (u i))
    (x_i : S i) : sliceDiscontinuitySet u i x_i = ∅ := by
  ext x_neg
  simp only [mem_sliceDiscontinuitySet_iff, Set.mem_empty_iff_false, iff_false, Classical.not_not]
  exact (hcont.comp (continuous_combineStrategy_right i x_i)).continuousAt

/-- The continuity slice $(D_i(x_i))^{\mathrm{c}}$ is always a $G_\delta$ subset of
$\prod_{j \ne i} S_j$. -/
theorem isGδ_compl_sliceDiscontinuitySet {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ j, TopologicalSpace (S j)] (u : ι → (∀ j, S j) → ℝ) (i : ι) (x_i : S i) :
    IsGδ (sliceDiscontinuitySet u i x_i)ᶜ := by
  have heq : (sliceDiscontinuitySet u i x_i)ᶜ =
      {x_neg | ContinuousAt (fun y_neg ↦ u i (combineStrategy i x_i y_neg)) x_neg} := by
    ext x_neg
    exact notMem_sliceDiscontinuitySet_iff
  rw [heq]
  exact IsGδ.setOfPred_continuousAt _

/-- Every opponent-slice discontinuity set $D_i(x_i)$ is Borel measurable on countable products of
second-countable Borel spaces, without any measurability hypothesis on $u$. -/
theorem measurableSet_sliceDiscontinuitySet {ι : Type*} [Countable ι] [DecidableEq ι]
    {S : ι → Type*} [∀ j, TopologicalSpace (S j)] [∀ j, SecondCountableTopology (S j)]
    [∀ j, MeasurableSpace (S j)] [∀ j, OpensMeasurableSpace (S j)]
    (u : ι → (∀ j, S j) → ℝ) (i : ι) (x_i : S i) :
    MeasurableSet (sliceDiscontinuitySet u i x_i) :=
  measurableSet_setOf_not_continuousAt _

end OpponentSlice

end GameTheory
