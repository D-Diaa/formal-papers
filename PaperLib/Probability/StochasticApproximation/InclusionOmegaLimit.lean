/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.LyapunovLimit
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import PaperLib.Probability.StochasticApproximation.RecursiveInclusion

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# $\omega$-Limit Sets of Differential Inclusion Asymptotic Pseudotrajectories

This module characterizes the $\omega$-limit sets of bounded continuous paths and bounded
asymptotic pseudotrajectories of autonomous Marchaud differential inclusions
$\dot{y}(t) \in H(y(t))$ (Benaïm 1996, Prop. 4.1; Benaïm–Hofbauer–Sorin 2005, Thm. 3.6),
strictly under standard Lean axioms:

1. **Connectedness and discrete attraction of `aptOmegaLimit`**
   (`ProbabilityTheory.isConnected_aptOmegaLimit_of_continuous`,
   `ProbabilityTheory.tendsto_infDist_stepClock_aptOmegaLimit`): any path continuous on
   $[0, \infty)$ remaining in a compact subset of a metric space has a connected $\omega$-limit
   set, and any discrete iterate sequence remaining in a compact subset of a normed space
   approaches the $\omega$-limit set of its piecewise-linear interpolation.
2. **Differential-inclusion invariance and internal chain transitivity**
   (`ProbabilityTheory.IsDiffInclusionInvariant`,
   `ProbabilityTheory.IsDiffInclusionInternallyChainTransitive`): two-sided solution invariance
   and internal chain transitivity by finite-horizon solution chains contained in the limit set.
3. **Compactness of bounded Marchaud solution segments**
   (`ProbabilityTheory.exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn`,
   `ProbabilityTheory.exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn_of_tendsto_infDist`):
   every sequence of forward solutions of a Marchaud differential inclusion on $[0, T]$ staying
   in a compact set admits a uniformly convergent subsequence whose limit is again a solution
   (and lies inside any closed nonempty set approached by the sequence).
4. **Benaïm–Hofbauer–Sorin limit-set characterization**
   (`ProbabilityTheory.IsDiffInclusionAPT.omegaLimit_properties`): the $\omega$-limit set of a
   bounded continuous asymptotic pseudotrajectory of a Marchaud differential inclusion on a
   finite-dimensional real normed space is nonempty, compact, connected, invariant, internally
   chain transitive, and attracts the trajectory.
5. **Non-vacuity and sharpness witnesses**
   (`ProbabilityTheory.omegaLimit_properties_exp_neg_witness`,
   `ProbabilityTheory.not_isDiffInclusionInvariant_singleton_one_neg`,
   `ProbabilityTheory.not_isDiffInclusionInternallyChainTransitive_singleton_one_neg`).

## Main declarations

- `ProbabilityTheory.isConnected_aptOmegaLimit_of_continuous`,
  `ProbabilityTheory.tendsto_infDist_stepClock_aptOmegaLimit`.
- `ProbabilityTheory.IsDiffInclusionInvariant`,
  `ProbabilityTheory.isDiffInclusionInvariant_iff`,
  `ProbabilityTheory.IsDiffInclusionInvariant.exists_forward_sol`.
- `ProbabilityTheory.IsDiffInclusionInternallyChainTransitive`,
  `ProbabilityTheory.isDiffInclusionInternallyChainTransitive_iff`.
- `ProbabilityTheory.IsForwardDiffInclusionSolOn.mono`,
  `ProbabilityTheory.IsForwardDiffInclusionSolOn.shift`.
- `ProbabilityTheory.exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn`,
  `ProbabilityTheory.exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn_of_tendsto_infDist`.
- `ProbabilityTheory.IsDiffInclusionAPT.omegaLimit_properties`.
- `ProbabilityTheory.omegaLimit_properties_exp_neg_witness`,
  `ProbabilityTheory.not_isDiffInclusionInvariant_singleton_one_neg`,
  `ProbabilityTheory.not_isDiffInclusionInternallyChainTransitive_singleton_one_neg`.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-! ## 1. Connectedness and Discrete Attraction of `aptOmegaLimit` -/

section ConnectedAndDiscrete

variable {M : Type*} [MetricSpace M]

/-- If `X : ℝ → M` is continuous on `[0, ∞)` and remains in a compact subset `K` of a metric
space `M` for all `t ≥ 0`, then its continuous-time $\omega$-limit set `aptOmegaLimit X` is
connected. -/
theorem isConnected_aptOmegaLimit_of_continuous {X : ℝ → M} {K : Set M}
    (hX_cont : ContinuousOn X (Set.Ici 0)) (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) :
    IsConnected (aptOmegaLimit X) := by
  obtain ⟨hne, _, hcomp⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  refine ⟨hne, fun U V hU hV hsub hLU hLV ↦ ?_⟩
  by_contra hdisj
  have hL_disj : aptOmegaLimit X ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  let A : Set M := aptOmegaLimit X \ V
  let B : Set M := aptOmegaLimit X \ U
  have hA_eq : A = aptOmegaLimit X ∩ U := by
    ext z
    constructor
    · rintro ⟨hzL, hzV⟩
      exact ⟨hzL, (hsub hzL).resolve_right hzV⟩
    · rintro ⟨hzL, hzU⟩
      refine ⟨hzL, fun hzV ↦ ?_⟩
      have hmem : z ∈ aptOmegaLimit X ∩ (U ∩ V) := ⟨hzL, hzU, hzV⟩
      rw [hL_disj] at hmem
      exact hmem
  have hB_eq : B = aptOmegaLimit X ∩ V := by
    ext z
    constructor
    · rintro ⟨hzL, hzU⟩
      exact ⟨hzL, (hsub hzL).resolve_left hzU⟩
    · rintro ⟨hzL, hzV⟩
      refine ⟨hzL, fun hzU ↦ ?_⟩
      have hmem : z ∈ aptOmegaLimit X ∩ (U ∩ V) := ⟨hzL, hzU, hzV⟩
      rw [hL_disj] at hmem
      exact hmem
  have hA_comp : IsCompact A := hcomp.diff hV
  have hB_closed : IsClosed B := hcomp.isClosed.sdiff hU
  have hAB_sub : A ⊆ Bᶜ := by
    intro z hzA hzB
    exact hzA.2 ((hB_eq ▸ hzB).2)
  obtain ⟨r, hr_pos, hr_sub⟩ := hA_comp.exists_thickening_subset_open hB_closed.isOpen_compl hAB_sub
  let U₁ : Set M := Metric.thickening (r / 2) A
  let V₁ : Set M := Metric.thickening (r / 2) B
  have hU₁V₁_disj : Disjoint U₁ V₁ := by
    rw [Set.disjoint_left]
    intro z hzU₁ hzV₁
    obtain ⟨a, haA, hza⟩ := Metric.mem_thickening_iff.mp hzU₁
    obtain ⟨b, hbB, hzb⟩ := Metric.mem_thickening_iff.mp hzV₁
    have hba : dist b a < r := calc
      dist b a ≤ dist b z + dist z a := dist_triangle b z a
      _ = dist z b + dist z a := by rw [dist_comm b z]
      _ < r / 2 + r / 2 := add_lt_add hzb hza
      _ = r := add_halves r
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨a, haA, hba⟩) hbB
  have hL_eq : aptOmegaLimit X = A ∪ B := by
    ext z
    simp only [A, B, hA_eq, hB_eq, mem_union, mem_inter_iff]
    constructor
    · intro hzL
      rcases hsub hzL with hzU | hzV
      · exact Or.inl ⟨hzL, hzU⟩
      · exact Or.inr ⟨hzL, hzV⟩
    · rintro (⟨hzL, _⟩ | ⟨hzL, _⟩) <;> exact hzL
  obtain ⟨_, _, hdist_zero⟩ := tendsto_infDist_of_aptOmegaLimit_subset hK hXK Subset.rfl
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hdist_zero (r / 2) (half_pos hr_pos)
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hX_sub : X '' Set.Ici T ⊆ U₁ ∪ V₁ := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
    have hinf_lt : Metric.infDist (X t) (aptOmegaLimit X) < r / 2 := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hT₀ t ht0
    obtain ⟨z, hzL, hdz⟩ := (Metric.infDist_lt_iff hne).mp hinf_lt
    rw [hL_eq] at hzL
    rcases hzL with hzA | hzB
    · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨z, hzA, hdz⟩)
    · exact Or.inr (Metric.mem_thickening_iff.mpr ⟨z, hzB, hdz⟩)
  obtain ⟨a, ha⟩ := hLU
  have haA : a ∈ A := hA_eq.symm ▸ ha
  obtain ⟨τ₁, hτ₁_top, hτ₁_lim⟩ := mem_aptOmegaLimit_iff.mp ha.1
  obtain ⟨n₁, hn₁_ge, hn₁_mem⟩ :=
    ((hτ₁_top.eventually_ge_atTop T).and
      (hτ₁_lim.eventually (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening (half_pos hr_pos) A haA)))).exists
  obtain ⟨b, hb⟩ := hLV
  have hbB : b ∈ B := hB_eq.symm ▸ hb
  obtain ⟨τ₂, hτ₂_top, hτ₂_lim⟩ := mem_aptOmegaLimit_iff.mp hb.1
  obtain ⟨n₂, hn₂_ge, hn₂_mem⟩ :=
    ((hτ₂_top.eventually_ge_atTop T).and
      (hτ₂_lim.eventually (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening (half_pos hr_pos) B hbB)))).exists
  have hpre : IsPreconnected (X '' Set.Ici T) :=
    isPreconnected_Ici.image X (hX_cont.mono (Set.Ici_subset_Ici.mpr hT_nn))
  obtain ⟨z, _, hzU₁, hzV₁⟩ := hpre U₁ V₁ Metric.isOpen_thickening Metric.isOpen_thickening
    hX_sub ⟨X (τ₁ n₁), ⟨τ₁ n₁, hn₁_ge, rfl⟩, hn₁_mem⟩
    ⟨X (τ₂ n₂), ⟨τ₂ n₂, hn₂_ge, rfl⟩, hn₂_mem⟩
  exact Set.disjoint_left.mp hU₁V₁_disj hzU₁ hzV₁

/-- If `a : ℕ → ℝ` is positive and non-summable and the discrete iterates `x : ℕ → E` stay in a
compact subset `K` of a real normed space `E`, then `x n` approaches the continuous-time
$\omega$-limit set `aptOmegaLimit (interpolatedPath a x)` as `n → ∞`. -/
theorem tendsto_infDist_stepClock_aptOmegaLimit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {x : ℕ → E} {K : Set E} (hK : IsCompact K) (hxK : ∀ n, x n ∈ K) :
    Tendsto (fun n ↦ Metric.infDist (x n) (aptOmegaLimit (interpolatedPath a x))) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη_pos, hseq⟩ := hnot
  choose n hn_ge hn_far using hseq
  obtain ⟨z, _, φ, hφ_mono, hz_lim⟩ := hK.tendsto_subseq fun k ↦ hxK (n k)
  have hclock_top : Tendsto (stepClock a) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable (fun k ↦ (ha_pos k).le)).mpr ha_div
  have hn_top : Tendsto (fun j ↦ n (φ j)) atTop atTop :=
    (tendsto_atTop_mono hn_ge tendsto_id).comp hφ_mono.tendsto_atTop
  have hz_mem : z ∈ aptOmegaLimit (interpolatedPath a x) := by
    refine mem_aptOmegaLimit_iff.mpr ⟨fun j ↦ stepClock a (n (φ j)), hclock_top.comp hn_top, ?_⟩
    simp_rw [interpolatedPath_stepClock ha_pos x]
    exact hz_lim
  have hinf_lim :
      Tendsto (fun j ↦ Metric.infDist (x (n (φ j))) (aptOmegaLimit (interpolatedPath a x)))
        atTop (𝓝 0) := by
    rw [← Metric.infDist_zero_of_mem hz_mem]
    exact ((Metric.continuous_infDist_pt (aptOmegaLimit (interpolatedPath a x))).tendsto z).comp
      hz_lim
  have hge : ∀ j, η ≤ Metric.infDist (x (n (φ j))) (aptOmegaLimit (interpolatedPath a x)) := by
    intro j
    have hd := hn_far (φ j)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
  linarith [ge_of_tendsto hinf_lim (Eventually.of_forall hge)]

end ConnectedAndDiscrete

/-! ## 2. Differential-Inclusion Invariance and Internal Chain Transitivity -/

section InvarianceAndICT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `L ⊆ E` is *invariant* under the forward differential inclusion
$\dot{\gamma}(t) \in H(\gamma(t))$ if every point `x ∈ L` admits a complete two-sided solution
`γ : ℝ → E` with `γ 0 = x` and `γ t ∈ L` for all `t ∈ ℝ`. -/
def IsDiffInclusionInvariant (H : E → Set E) (L : Set E) : Prop :=
  ∀ x ∈ L, ∃ γ : ℝ → E,
    (∀ s : ℝ, ∀ T > 0, IsForwardDiffInclusionSolOn H T (fun t ↦ γ (s + t))) ∧
    γ 0 = x ∧ ∀ t : ℝ, γ t ∈ L

/-- Definitional characterization of `ProbabilityTheory.IsDiffInclusionInvariant`. -/
theorem isDiffInclusionInvariant_iff {H : E → Set E} {L : Set E} :
    IsDiffInclusionInvariant H L ↔
      ∀ x ∈ L, ∃ γ : ℝ → E,
        (∀ s : ℝ, ∀ T > 0, IsForwardDiffInclusionSolOn H T (fun t ↦ γ (s + t))) ∧
        γ 0 = x ∧ ∀ t : ℝ, γ t ∈ L :=
  Iff.rfl

/-- Every point of a differential-inclusion invariant set `L` admits a global forward solution
staying in `L` for all `t ≥ 0`. -/
theorem IsDiffInclusionInvariant.exists_forward_sol {H : E → Set E} {L : Set E}
    (hL : IsDiffInclusionInvariant H L) {x : E} (hx : x ∈ L) :
    ∃ γ : ℝ → E, IsForwardDiffInclusionSol H γ ∧ γ 0 = x ∧ ∀ t ≥ 0, γ t ∈ L := by
  obtain ⟨γ, hsol, h0, hmem⟩ := hL x hx
  refine ⟨γ, isForwardDiffInclusionSol_iff.mpr fun T hT ↦ ?_, h0, fun t _ ↦ hmem t⟩
  simpa only [zero_add] using hsol 0 T hT

/-- A set `L ⊆ E` is *internally chain transitive* for the forward differential inclusion
$\dot{\gamma}(t) \in H(\gamma(t))$ if for all `x, y ∈ L` and tolerances `δ > 0`, `T > 0`, there
is a finite `(δ, T)`-chain from `x` to `y` formed by forward solution segments of duration at
least `T` remaining entirely inside `L`. -/
def IsDiffInclusionInternallyChainTransitive (H : E → Set E) (L : Set E) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∀ δ > 0, ∀ T > 0,
    ∃ k : ℕ, 0 < k ∧
      ∃ (p : Fin (k + 1) → E) (τ : Fin k → ℝ) (γ : Fin k → ℝ → E),
        p 0 = x ∧ p (Fin.last k) = y ∧ (∀ i, p i ∈ L) ∧
        ∀ i : Fin k, T ≤ τ i ∧ IsForwardDiffInclusionSolOn H (τ i) (γ i) ∧
          γ i 0 = p i.castSucc ∧ (∀ t ∈ Set.Icc 0 (τ i), γ i t ∈ L) ∧
          dist (γ i (τ i)) (p i.succ) < δ

/-- Definitional characterization of
`ProbabilityTheory.IsDiffInclusionInternallyChainTransitive`. -/
theorem isDiffInclusionInternallyChainTransitive_iff {H : E → Set E} {L : Set E} :
    IsDiffInclusionInternallyChainTransitive H L ↔
      ∀ x ∈ L, ∀ y ∈ L, ∀ δ > 0, ∀ T > 0,
        ∃ k : ℕ, 0 < k ∧
          ∃ (p : Fin (k + 1) → E) (τ : Fin k → ℝ) (γ : Fin k → ℝ → E),
            p 0 = x ∧ p (Fin.last k) = y ∧ (∀ i, p i ∈ L) ∧
            ∀ i : Fin k, T ≤ τ i ∧ IsForwardDiffInclusionSolOn H (τ i) (γ i) ∧
              γ i 0 = p i.castSucc ∧ (∀ t ∈ Set.Icc 0 (τ i), γ i t ∈ L) ∧
              dist (γ i (τ i)) (p i.succ) < δ :=
  Iff.rfl

/-- Restricting a finite-horizon forward differential inclusion solution to a shorter horizon
`[0, T₁] ⊆ [0, T₂]`. -/
theorem IsForwardDiffInclusionSolOn.mono {H : E → Set E} {T₁ T₂ : ℝ} {γ : ℝ → E}
    (hγ : IsForwardDiffInclusionSolOn H T₂ γ) (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    IsForwardDiffInclusionSolOn H T₁ γ := by
  rw [isForwardDiffInclusionSolOn_iff_isDiffInclusionSolOn] at hγ ⊢
  exact hγ.mono h0 h12

/-- Time-shifting a finite-horizon forward differential inclusion solution on `[0, T + s]` by
`s ≥ 0` yields a solution on `[0, T]`. -/
theorem IsForwardDiffInclusionSolOn.shift {H : E → Set E} {T s : ℝ} {γ : ℝ → E}
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hγ : IsForwardDiffInclusionSolOn H (T + s) γ) :
    IsForwardDiffInclusionSolOn H T (fun t ↦ γ (t + s)) := by
  rw [isForwardDiffInclusionSolOn_iff_isDiffInclusionSolOn] at hγ ⊢
  exact hγ.shift hs hT

private lemma isForwardDiffInclusionSolOn_congr {H : E → Set E} {T : ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ : IsForwardDiffInclusionSolOn H T γ₁) (h0 : 0 ≤ T)
    (heq : ∀ t ∈ Set.Icc 0 T, γ₁ t = γ₂ t) :
    IsForwardDiffInclusionSolOn H T γ₂ := by
  obtain ⟨v, hv_int, hrep, hae⟩ := isForwardDiffInclusionSolOn_iff.mp hγ
  refine isForwardDiffInclusionSolOn_iff.mpr ⟨v, hv_int, fun t ht ↦ ?_, ?_⟩
  · rw [← heq t ht, ← heq 0 ⟨le_rfl, h0⟩]
    exact hrep t ht
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht hmem
    rwa [← heq t ht]

end InvarianceAndICT

/-! ## 3. Compactness of Bounded Marchaud Solution Segments -/

section SolutionCompactness

private lemma convex_thickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (ε : ℝ) : Convex ℝ (Metric.thickening ε s) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · obtain ⟨x₀, hx₀, hdx⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y₀, hy₀, hdy⟩ := Metric.mem_thickening_iff.mp hy
    refine Metric.mem_thickening_iff.mpr ⟨a • x₀ + b • y₀, hs hx₀ hy₀ ha hb hab, ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have hsub : (a • x + b • y) - (a • x₀ + b • y₀) = a • (x - x₀) + b • (y - y₀) := by module
    rw [hsub]
    calc ‖a • (x - x₀) + b • (y - y₀)‖
        ≤ ‖a • (x - x₀)‖ + ‖b • (y - y₀)‖ := norm_add_le _ _
      _ = a * ‖x - x₀‖ + b * ‖y - y₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ε + b * ε :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hdx ha_pos)
            (mul_le_mul_of_nonneg_left hdy.le hb)
      _ = (a + b) * ε := by ring
      _ = ε := by rw [hab, one_mul]

/-- **Compactness of bounded Marchaud solution segments**: on a finite-dimensional real normed
space `E`, if `H : E → Set E` is a Marchaud map and `γ : ℕ → ℝ → E` is a sequence of forward
solutions on `[0, T]` (`T > 0`) remaining in a compact set `K`, then there exist a limit curve
`y : ℝ → E` and a strictly increasing subsequence `φ : ℕ → ℕ` such that `y` is a forward solution
on `[0, T]`, `y` stays in `K` on `[0, T]`, and `γ ∘ φ` converges uniformly to `y` on `[0, T]`. -/
theorem exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) {T : ℝ} (hT : 0 < T)
    {K : Set E} (hK : IsCompact K) {γ : ℕ → ℝ → E}
    (hsol : ∀ n, IsForwardDiffInclusionSolOn H T (γ n))
    (hγK : ∀ n, ∀ t ∈ Set.Icc 0 T, γ n t ∈ K) :
    ∃ (y : ℝ → E) (φ : ℕ → ℕ), StrictMono φ ∧ IsForwardDiffInclusionSolOn H T y ∧
      (∀ t ∈ Set.Icc 0 T, y t ∈ K) ∧
      TendstoUniformlyOn (fun j ↦ γ (φ j)) y atTop (Set.Icc 0 T) := by
  obtain ⟨M, hM_nn, hM⟩ := hH.isLocallyBounded.exists_bound_on_isCompact hK
  let M_nn : ℝ≥0 := ⟨M, hM_nn⟩
  have hγ_lip : ∀ n, LipschitzOnWith M_nn (γ n) (Set.Icc 0 T) := by
    intro n
    obtain ⟨v, hv_int, hrep, hae⟩ := isForwardDiffInclusionSolOn_iff.mp (hsol n)
    refine ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht hv_mem
    exact hM (γ n t) (hγK n t ht) (v t) hv_mem
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK.isBounded
  let g : ℕ → Set.Icc (0 : ℝ) T →ᵇ E := fun n ↦
    { toFun := fun u ↦ γ n u.1
      continuous_toFun := (hγ_lip n).continuousOn.comp_continuous continuous_subtype_val
        (fun u ↦ u.2)
      map_bounded' := ⟨C, fun u₁ u₂ ↦ hC (hγK n u₁.1 u₁.2) (hγK n u₂.1 u₂.2)⟩ }
  have hg_lip : ∀ n, LipschitzWith M_nn (g n) := fun n u₁ u₂ ↦
    hγ_lip n u₁.2 u₂.2
  have hg_in_K : ∀ f ∈ Set.range g, ∀ u : Set.Icc (0 : ℝ) T, f u ∈ K := by
    rintro _ ⟨n, rfl⟩ u
    exact hγK n u.1 u.2
  have hg_equi : Equicontinuous ((↑) : Set.range g → Set.Icc (0 : ℝ) T → E) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    refine ⟨η / (M + 1), div_pos hη (by linarith), fun u₁ u₂ hu i ↦ ?_⟩
    rcases i with ⟨_, n, rfl⟩
    calc dist (g n u₁) (g n u₂) ≤ M * dist u₁ u₂ := LipschitzWith.dist_le_mul (hg_lip n) u₁ u₂
      _ ≤ (M + 1) * dist u₁ u₂ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left hu (by linarith)
      _ = η := mul_div_cancel₀ η (by linarith)
  have hcomp_cl := BoundedContinuousFunction.arzela_ascoli K hK (Set.range g)
    (fun f u hf ↦ hg_in_K f hf u) hg_equi
  obtain ⟨y₀, _, φ, hφ_mono, hy₀_lim⟩ :=
    hcomp_cl.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let clampIcc : ℝ → Set.Icc (0 : ℝ) T := fun t ↦
    ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩⟩
  let y : ℝ → E := fun t ↦ y₀ (clampIcc t)
  have hy_eq_y₀ : ∀ u : Set.Icc (0 : ℝ) T, y u.1 = y₀ u := fun u ↦ by
    dsimp only [y, clampIcc]
    congr 1; ext; simp [min_eq_left u.2.2, max_eq_right u.2.1]
  have hunif : TendstoUniformlyOn (fun j ↦ γ (φ j)) y atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hy₀_lim.eventually (Metric.ball_mem_nhds y₀ hε)] with j hj t ht
    rw [hy_eq_y₀ ⟨t, ht⟩, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (Metric.mem_ball.mp hj)
  have hyK : ∀ t ∈ Set.Icc 0 T, y t ∈ K := by
    intro t ht
    have hpt : Tendsto (fun j ↦ γ (φ j) t) atTop (𝓝 (y t)) :=
      hunif.tendsto_at ht
    exact hK.isClosed.mem_of_tendsto hpt (Eventually.of_forall fun j ↦ hγK (φ j) t ht)
  have hy_lip : LipschitzOnWith M_nn y (Set.Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [hy_eq_y₀ ⟨t₁, ht₁⟩, hy_eq_y₀ ⟨t₂, ht₂⟩, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (show 0 ≤ (M_nn : ℝ) from M_nn.2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy₀_dist : Tendsto (fun j ↦ dist (g (φ j)) y₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hy₀_lim
    have hlim_zero : Tendsto
        (fun j ↦ dist (g (φ j)) y₀ + (M_nn : ℝ) * dist t₁ t₂ + dist (g (φ j)) y₀)
        atTop (𝓝 ((M_nn : ℝ) * dist t₁ t₂)) := by
      simpa only [zero_add, add_zero] using
        (hy₀_dist.add tendsto_const_nhds).add hy₀_dist
    refine ge_of_tendsto' hlim_zero fun j ↦ ?_
    have h1 : dist (y₀ ⟨t₁, ht₁⟩) (g (φ j) ⟨t₁, ht₁⟩) ≤ dist (g (φ j)) y₀ := by
      rw [dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist _
    have h2 : dist (g (φ j) ⟨t₁, ht₁⟩) (g (φ j) ⟨t₂, ht₂⟩) ≤ (M_nn : ℝ) * dist t₁ t₂ :=
      LipschitzWith.dist_le_mul (hg_lip (φ j)) ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have h3 : dist (g (φ j) ⟨t₂, ht₂⟩) (y₀ ⟨t₂, ht₂⟩) ≤ dist (g (φ j)) y₀ :=
      BoundedContinuousFunction.dist_coe_le_dist _
    linarith [dist_triangle (y₀ ⟨t₁, ht₁⟩) (g (φ j) ⟨t₁, ht₁⟩) (y₀ ⟨t₂, ht₂⟩),
      dist_triangle (g (φ j) ⟨t₁, ht₁⟩) (g (φ j) ⟨t₂, ht₂⟩) (y₀ ⟨t₂, ht₂⟩)]
  obtain ⟨v, hv_int, hy_rep, hv_deriv⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le hy_lip
  have hv_mem : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ H (y t) := by
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∈ Set.Ioo 0 T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0_ae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      have hT_ae : ∀ᵐ t : ℝ ∂volume, t ≠ T := by rw [ae_iff]; simp
      filter_upwards [h0_ae, hT_ae] with t ht0 htT ht_icc
      exact ⟨lt_of_le_of_ne ht_icc.1 (Ne.symm ht0), lt_of_le_of_ne ht_icc.2 htT⟩
    filter_upwards [hv_deriv, hae_Ioo] with t ⟨hdt, _⟩ ht_ioo
    rw [← (hH.isClosed_apply (y t)).closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      hH.exists_delta_subset_thickening (y t) (by positivity : 0 < η / 4)
    have hslope_right : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[>] 0) (𝓝 (v t)) :=
      hdt.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)
    have hev_slope : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖h⁻¹ • (y (t + h) - y t) - v t‖ < η / 4 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hslope_right (η / 4) (by positivity)
    let h_max : ℝ := min (T - t) (δ / (2 * (M + 1)))
    have hh_max_pos : 0 < h_max := lt_min (sub_pos.mpr ht_ioo.2) (by positivity)
    obtain ⟨h, hh_slope, hh_pos, hh_le⟩ := (hev_slope.and (Ioc_mem_nhdsGT hh_max_pos)).exists
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    have hth_icc : t + h ∈ Set.Icc 0 T :=
      ⟨by linarith [ht_ioo.1], by linarith [hh_le.trans (min_le_left _ _)]⟩
    let tol : ℝ := min (δ / 2) (h * η / 8)
    have htol_pos : 0 < tol := lt_min (by positivity) (by positivity)
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif tol htol_pos).exists
    obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := isForwardDiffInclusionSolOn_iff.mp (hsol (φ j))
    have hIoc_sub : Set.Ioc t (t + h) ⊆ Set.Icc 0 T := fun s hs ↦
      ⟨by linarith [ht_ioo.1, hs.1], by linarith [hth_icc.2, hs.2]⟩
    have hw_in_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
        w s ∈ Metric.thickening (η / 4) (H (y t)) := by
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))), w s ∈ H (γ (φ j) s) :=
        ae_restrict_of_ae_restrict_of_subset hIoc_sub hw_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_sub] with s hs hws
      have hs_icc : s ∈ Set.Icc 0 T := hIoc_sub hs
      have hd1 : dist (γ (φ j) s) (y s) < δ / 2 := by
        rw [dist_comm]
        exact (hj s hs_icc).trans_le (min_le_left _ _)
      have hd2 : dist (y s) (y t) < δ / 2 := by
        have hlip_s : dist (y s) (y t) ≤ M * dist s t :=
          hy_lip.dist_le_mul s hs_icc t ht_icc
        have hdst : dist s t ≤ h := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
          linarith [hs.2]
        have hh_bound : h ≤ δ / (2 * (M + 1)) := hh_le.trans (min_le_right _ _)
        calc dist (y s) (y t) ≤ M * dist s t := hlip_s
          _ ≤ M * h := mul_le_mul_of_nonneg_left hdst hM_nn
          _ ≤ M * (δ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hh_bound hM_nn
          _ < (M + 1) * (δ / (2 * (M + 1))) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = δ / 2 := by field_simp
      exact hδ_sub (γ (φ j) s) ((dist_triangle _ _ _).trans_lt (by linarith)) hws
    have hw_int_Ioc : IntegrableOn w (Set.Ioc t (t + h)) volume :=
      (hw_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht_icc.1 ht_icc.2)
        (Set.mem_uIcc_of_le hth_icc.1 hth_icc.2))).1
    have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc]
      simp [hh_pos]
    have hvol_top : volume (Set.Ioc t (t + h)) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have havg_mem : (⨍ s in Set.Ioc t (t + h), w s ∂volume) ∈
        closure (Metric.thickening (η / 4) (H (y t))) :=
      (convex_thickening (hH.convex (y t)) (η / 4)).set_average_mem_closure
        hvol_ne0 hvol_top hw_in_thick hw_int_Ioc
    have havg_eq : (⨍ s in Set.Ioc t (t + h), w s ∂volume) =
        h⁻¹ • (γ (φ j) (t + h) - γ (φ j) t) := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        show t + h - t = h by ring, ← intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
      congr 1
      have hsub_int : ∫ s in t..(t + h), w s =
          (∫ s in (0 : ℝ)..(t + h), w s) - ∫ s in (0 : ℝ)..t, w s := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hw_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
            (Set.mem_uIcc_of_le ht_icc.1 ht_icc.2)))
          (hw_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht_icc.1 ht_icc.2)
            (Set.mem_uIcc_of_le hth_icc.1 hth_icc.2)))
        rw [eq_sub_iff_add_eq, add_comm]
        exact hadd
      rw [hsub_int, hw_rep (t + h) hth_icc, hw_rep t ht_icc]
      abel
    rw [havg_eq] at havg_mem
    obtain ⟨z', hz', hdz'⟩ := Metric.mem_closure_iff.mp havg_mem (η / 8) (by positivity)
    obtain ⟨w₀, hw₀_mem, hdw₀⟩ := Metric.mem_thickening_iff.mp hz'
    refine ⟨w₀, hw₀_mem, ?_⟩
    have hdiff_slope : dist (h⁻¹ • (y (t + h) - y t)) (h⁻¹ • (γ (φ j) (t + h) - γ (φ j) t)) <
        η / 4 := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
      have hrearr : (y (t + h) - y t) - (γ (φ j) (t + h) - γ (φ j) t) =
          (y (t + h) - γ (φ j) (t + h)) - (y t - γ (φ j) t) := by abel
      rw [hrearr]
      have hd_th : ‖y (t + h) - γ (φ j) (t + h)‖ < h * η / 8 := by
        rw [← dist_eq_norm]
        exact (hj (t + h) hth_icc).trans_le (min_le_right _ _)
      have hd_t : ‖y t - γ (φ j) t‖ < h * η / 8 := by
        rw [← dist_eq_norm]
        exact (hj t ht_icc).trans_le (min_le_right _ _)
      calc h⁻¹ * ‖(y (t + h) - γ (φ j) (t + h)) - (y t - γ (φ j) t)‖
          ≤ h⁻¹ * (‖y (t + h) - γ (φ j) (t + h)‖ + ‖y t - γ (φ j) t‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hh_pos.le)
        _ < h⁻¹ * (h * η / 8 + h * η / 8) :=
            mul_lt_mul_of_pos_left (add_lt_add hd_th hd_t) (inv_pos.mpr hh_pos)
        _ = η / 4 := by field_simp; ring
    have hd_vt : dist (v t) (h⁻¹ • (y (t + h) - y t)) < η / 4 := by
      rw [dist_comm, dist_eq_norm]; exact hh_slope
    have htri1 := dist_triangle (v t) (h⁻¹ • (y (t + h) - y t))
      (h⁻¹ • (γ (φ j) (t + h) - γ (φ j) t))
    have htri2 := dist_triangle (v t) (h⁻¹ • (γ (φ j) (t + h) - γ (φ j) t)) z'
    have htri3 := dist_triangle (v t) z' w₀
    linarith
  exact ⟨y, φ, hφ_mono, isForwardDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hy_rep, hv_mem⟩,
    hyK, hunif⟩

/-- If a sequence of bounded forward solutions of a Marchaud differential inclusion on `[0, T]`
approaches a nonempty closed set `L` pointwise on `[0, T]`, then the uniformly convergent limit
solution stays inside `L` on `[0, T]`. -/
theorem exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn_of_tendsto_infDist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) {T : ℝ} (hT : 0 < T)
    {K L : Set E} (hK : IsCompact K) (hL_closed : IsClosed L) (hL_ne : L.Nonempty)
    {γ : ℕ → ℝ → E} (hsol : ∀ n, IsForwardDiffInclusionSolOn H T (γ n))
    (hγK : ∀ n, ∀ t ∈ Set.Icc 0 T, γ n t ∈ K)
    (hγL : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ Metric.infDist (γ n t) L) atTop (𝓝 0)) :
    ∃ (y : ℝ → E) (φ : ℕ → ℕ), StrictMono φ ∧ IsForwardDiffInclusionSolOn H T y ∧
      (∀ t ∈ Set.Icc 0 T, y t ∈ L) ∧
      TendstoUniformlyOn (fun j ↦ γ (φ j)) y atTop (Set.Icc 0 T) := by
  obtain ⟨y, φ, hφ_mono, hy_sol, _, hunif⟩ :=
    exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn hH hT hK hsol hγK
  refine ⟨y, φ, hφ_mono, hy_sol, fun t ht ↦ ?_, hunif⟩
  have hlim1 : Tendsto (fun j ↦ Metric.infDist (γ (φ j) t) L) atTop (𝓝 (Metric.infDist (y t) L)) :=
    ((Metric.continuous_infDist_pt L).tendsto (y t)).comp (hunif.tendsto_at ht)
  have hlim0 : Tendsto (fun j ↦ Metric.infDist (γ (φ j) t) L) atTop (𝓝 0) :=
    (hγL t ht).comp hφ_mono.tendsto_atTop
  exact (hL_closed.mem_iff_infDist_zero hL_ne).mpr (tendsto_nhds_unique hlim1 hlim0)

end SolutionCompactness

/-! ## 4. Benaïm–Hofbauer–Sorin Limit-Set Characterization (Theorem 3.6) -/

section LimitSetTheorem

private lemma exists_closedBall_covering {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨max R 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
  exact h1.trans (le_max_left _ _)

private lemma exists_sol_in_omegaLimit_shadowing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) {X : ℝ → E} {K : Set E}
    (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) (hAPT : IsDiffInclusionAPT H X)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ S₁ : ℝ, 0 ≤ S₁ ∧ ∀ s ≥ S₁, ∃ γ : ℝ → E,
      IsForwardDiffInclusionSolOn H T γ ∧
      (∀ t ∈ Set.Icc 0 T, γ t ∈ aptOmegaLimit X) ∧
      (∀ t ∈ Set.Icc 0 T, ‖X (s + t) - γ t‖ < η) := by
  obtain ⟨hne, _, _⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  obtain ⟨_, _, hdist_zero⟩ := tendsto_infDist_of_aptOmegaLimit_subset hK hXK Subset.rfl
  obtain ⟨R, hR_nn, hR⟩ := exists_closedBall_covering hK
  by_contra hnot
  push Not at hnot
  have hbad : ∀ k : ℕ, ∃ s : ℝ, max (k : ℝ) 0 ≤ s ∧
      (∃ y : ℝ → E, IsForwardDiffInclusionSolOn H T y ∧
        ∀ t ∈ Set.Icc 0 T, ‖X (s + t) - y t‖ < 1 / ((k : ℝ) + 1)) ∧
      (∀ t ≥ s, Metric.infDist (X t) (aptOmegaLimit X) < 1 / ((k : ℝ) + 1)) ∧
      (∀ γ : ℝ → E, IsForwardDiffInclusionSolOn H T γ →
        (∀ t ∈ Set.Icc 0 T, γ t ∈ aptOmegaLimit X) →
        ∃ t ∈ Set.Icc 0 T, η ≤ ‖X (s + t) - γ t‖) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨S₀, hS₀_nn, hS₀⟩ := isDiffInclusionAPT_iff.mp hAPT T hT (1 / ((k : ℝ) + 1)) hpos
    obtain ⟨S_d, hS_d⟩ := Metric.tendsto_atTop.mp hdist_zero (1 / ((k : ℝ) + 1)) hpos
    let M₀ : ℝ := max (max (k : ℝ) S₀) (max S_d 0)
    have hM₀_nn : 0 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨s, hs_ge, hs_no⟩ := hnot M₀ hM₀_nn
    refine ⟨s, max_le (((le_max_left _ _).trans (le_max_left _ _)).trans hs_ge)
        (hM₀_nn.trans hs_ge),
      hS₀ s (((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge),
      fun t ht ↦ ?_, hs_no⟩
    have ht_d : S_d ≤ t := (((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge).trans ht
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hS_d t ht_d
  choose s hs_ge hy_ex hs_dist hs_no using hbad
  choose y hy_sol hy_approx using hy_ex
  have hy_ball : ∀ k, ∀ t ∈ Set.Icc 0 T, y k t ∈ Metric.closedBall (0 : E) (R + 1) := by
    intro k t ht
    rw [mem_closedBall, dist_zero_right]
    have hst_nn : 0 ≤ s k + t := by linarith [(le_max_right (k : ℝ) 0).trans (hs_ge k), ht.1]
    have h1 : ‖X (s k + t) - y k t‖ < 1 :=
      (hy_approx k t ht).trans_le ((div_le_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    calc ‖y k t‖ = ‖X (s k + t) - (X (s k + t) - y k t)‖ := by abel_nf
      _ ≤ ‖X (s k + t)‖ + ‖X (s k + t) - y k t‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith [hR (X (s k + t)) (hXK (s k + t) hst_nn)]
  have hy_inf : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ Metric.infDist (y k t) (aptOmegaLimit X)) atTop (𝓝 0) := by
    intro t ht
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
      (show Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    have h1 := Metric.infDist_le_infDist_add_dist (x := y k t) (y := X (s k + t))
      (s := aptOmegaLimit X)
    have h2 : dist (y k t) (X (s k + t)) < 1 / ((k : ℝ) + 1) := by
      rw [dist_comm, dist_eq_norm]; exact hy_approx k t ht
    have h3 : Metric.infDist (X (s k + t)) (aptOmegaLimit X) < 1 / ((k : ℝ) + 1) :=
      hs_dist k (s k + t) (by linarith [ht.1])
    linarith
  obtain ⟨γ, φ, hφ_mono, hγ_sol, hγL, hunif⟩ :=
    exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn_of_tendsto_infDist hH hT
      (isCompact_closedBall (0 : E) (R + 1)) (isClosed_aptOmegaLimit X) hne hy_sol hy_ball hy_inf
  have hev_unif := Metric.tendstoUniformlyOn_iff.mp hunif (η / 2) (half_pos hη)
  have hev_inv : ∀ᶠ j : ℕ in atTop, 1 / ((φ j : ℝ) + 1) < η / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hη))
  obtain ⟨j, hj_unif, hj_inv⟩ := (hev_unif.and hev_inv).exists
  obtain ⟨t, ht, hfar⟩ := hs_no (φ j) γ hγ_sol hγL
  have hclose : ‖X (s (φ j) + t) - γ t‖ < η := by
    have h1 : ‖X (s (φ j) + t) - y (φ j) t‖ < η / 2 := (hy_approx (φ j) t ht).trans hj_inv
    have h2 : ‖y (φ j) t - γ t‖ < η / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hj_unif t ht
    calc ‖X (s (φ j) + t) - γ t‖
        = ‖(X (s (φ j) + t) - y (φ j) t) + (y (φ j) t - γ t)‖ := by abel_nf
      _ ≤ ‖X (s (φ j) + t) - y (φ j) t‖ + ‖y (φ j) t - γ t‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  linarith

private lemma isDiffInclusionInvariant_aptOmegaLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) {X : ℝ → E} {K : Set E}
    (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) (hAPT : IsDiffInclusionAPT H X) :
    IsDiffInclusionInvariant H (aptOmegaLimit X) := by
  obtain ⟨hne, _, _⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  obtain ⟨_, _, hdist_zero⟩ := tendsto_infDist_of_aptOmegaLimit_subset hK hXK Subset.rfl
  obtain ⟨R, _, hR⟩ := exists_closedBall_covering hK
  intro x hx
  obtain ⟨τ, hτ_top, hτ_lim⟩ := mem_aptOmegaLimit_iff.mp hx
  have hex_approx : ∀ N : ℕ, ∃ (k : ℕ) (z : ℝ → E),
      ((N : ℝ) + 1) ≤ τ k ∧
      dist (X (τ k)) x < 1 / ((N : ℝ) + 1) ∧
      (∀ t ≥ τ k - ((N : ℝ) + 1),
        Metric.infDist (X t) (aptOmegaLimit X) < 1 / ((N : ℝ) + 1)) ∧
      IsForwardDiffInclusionSolOn H (2 * ((N : ℝ) + 1)) z ∧
      ∀ u ∈ Set.Icc 0 (2 * ((N : ℝ) + 1)),
        ‖X ((τ k - ((N : ℝ) + 1)) + u) - z u‖ < 1 / ((N : ℝ) + 1) := by
    intro N
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    obtain ⟨S₀, _, hS₀⟩ :=
      isDiffInclusionAPT_iff.mp hAPT (2 * ((N : ℝ) + 1)) (by positivity)
        (1 / ((N : ℝ) + 1)) hpos
    obtain ⟨S_d, hS_d⟩ := Metric.tendsto_atTop.mp hdist_zero (1 / ((N : ℝ) + 1)) hpos
    let M₀ : ℝ := max (S₀ + ((N : ℝ) + 1)) (max (S_d + ((N : ℝ) + 1)) ((N : ℝ) + 1))
    obtain ⟨k, hk_ge, hk_dist⟩ :=
      ((hτ_top.eventually_ge_atTop M₀).and
        (hτ_lim.eventually (Metric.ball_mem_nhds x hpos))).exists
    have hs_S₀ : S₀ ≤ τ k - ((N : ℝ) + 1) := by
      linarith [(le_max_left _ _).trans hk_ge]
    obtain ⟨z, hz_sol, hz_approx⟩ := hS₀ (τ k - ((N : ℝ) + 1)) hs_S₀
    refine ⟨k, z, ((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge,
      Metric.mem_ball.mp hk_dist, fun t ht ↦ ?_, hz_sol, hz_approx⟩
    have ht_Sd : S_d ≤ t := by
      linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge]
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hS_d t ht_Sd
  choose k_seq z_seq hk_ge hk_dist hk_inf hz_sol hz_approx using hex_approx
  let γN : ℕ → ℝ → E := fun N t ↦ z_seq N (t + ((N : ℝ) + 1))
  have hγN_sol : ∀ m N : ℕ, m ≤ N →
      IsForwardDiffInclusionSolOn H (2 * ((m : ℝ) + 1))
        (fun u ↦ γN N (u - ((m : ℝ) + 1))) := by
    intro m N hmn
    have hdiff_nn : 0 ≤ ((N : ℝ) + 1) - ((m : ℝ) + 1) := by
      have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hsum_le : 2 * ((m : ℝ) + 1) + (((N : ℝ) + 1) - ((m : ℝ) + 1)) ≤
        2 * ((N : ℝ) + 1) := by
      have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hmono := (hz_sol N).mono (by positivity) hsum_le
    have hshift := hmono.shift hdiff_nn (by positivity)
    refine isForwardDiffInclusionSolOn_congr hshift (by positivity) fun u _ ↦ ?_
    dsimp only [γN]; congr 1; ring
  have hγN_ball : ∀ m N : ℕ, m ≤ N → ∀ u ∈ Set.Icc 0 (2 * ((m : ℝ) + 1)),
      γN N (u - ((m : ℝ) + 1)) ∈ Metric.closedBall (0 : E) (R + 1) := by
    intro m N hmn u hu
    rw [mem_closedBall, dist_zero_right]
    have hmN : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmn
    let v : ℝ := u - ((m : ℝ) + 1) + ((N : ℝ) + 1)
    have hv_icc : v ∈ Set.Icc 0 (2 * ((N : ℝ) + 1)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hst_nn : 0 ≤ (τ (k_seq N) - ((N : ℝ) + 1)) + v := by
      linarith [hk_ge N, hv_icc.1]
    have h1 : ‖X ((τ (k_seq N) - ((N : ℝ) + 1)) + v) - z_seq N v‖ < 1 :=
      (hz_approx N v hv_icc).trans_le ((div_le_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    calc ‖z_seq N v‖
        = ‖X ((τ (k_seq N) - ((N : ℝ) + 1)) + v) -
            (X ((τ (k_seq N) - ((N : ℝ) + 1)) + v) - z_seq N v)‖ := by abel_nf
      _ ≤ ‖X ((τ (k_seq N) - ((N : ℝ) + 1)) + v)‖ +
            ‖X ((τ (k_seq N) - ((N : ℝ) + 1)) + v) - z_seq N v‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith [hR _ (hXK _ hst_nn)]
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (y : ℝ → E), StrictMono ψ ∧ (∀ j, m ≤ φ (ψ j)) ∧
        IsForwardDiffInclusionSolOn H (2 * ((m : ℝ) + 1)) y ∧
        TendstoUniformlyOn (fun j u ↦ γN (φ (ψ j)) (u - ((m : ℝ) + 1))) y atTop
          (Set.Icc 0 (2 * ((m : ℝ) + 1))) := by
    intro m φ hφ
    have hm_le : ∀ j, m ≤ φ (j + m) := fun j ↦
      (Nat.le_add_left m j).trans (hφ.id_le (j + m))
    obtain ⟨y, ψ₀, hψ₀_mono, hy_sol, _, hunif⟩ :=
      exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn hH
        (by positivity : 0 < 2 * ((m : ℝ) + 1))
        (isCompact_closedBall (0 : E) (R + 1)) (fun j ↦ hγN_sol m _ (hm_le j))
        (fun j ↦ hγN_ball m _ (hm_le j))
    refine ⟨fun j ↦ ψ₀ j + m, y, fun a b hab ↦ Nat.add_lt_add_right (hψ₀_mono hab) m,
      fun j ↦ hm_le (ψ₀ j), hy_sol, hunif⟩
  let nextSub : ∀ (m : ℕ), {φ : ℕ → ℕ // StrictMono φ} → {φ : ℕ → ℕ // StrictMono φ} :=
    fun m ⟨φ, hφ⟩ ↦
      ⟨φ ∘ (hstep m φ hφ).choose, hφ.comp (hstep m φ hφ).choose_spec.choose_spec.1⟩
  let Φ : ℕ → {φ : ℕ → ℕ // StrictMono φ} := Nat.rec ⟨id, strictMono_id⟩ nextSub
  let y_lim : ℕ → ℝ → E := fun m ↦ (hstep m (Φ m).1 (Φ m).2).choose_spec.choose
  have hy_sol_m : ∀ m : ℕ, IsForwardDiffInclusionSolOn H (2 * ((m : ℝ) + 1)) (y_lim m) :=
    fun m ↦ (hstep m (Φ m).1 (Φ m).2).choose_spec.choose_spec.2.2.1
  have hy_unif_m : ∀ m : ℕ, TendstoUniformlyOn
      (fun j u ↦ γN ((Φ (m + 1)).1 j) (u - ((m : ℝ) + 1))) (y_lim m) atTop
      (Set.Icc 0 (2 * ((m : ℝ) + 1))) := fun m ↦
    (hstep m (Φ m).1 (Φ m).2).choose_spec.choose_spec.2.2.2
  have hΦ_tail : ∀ a b, a ≤ b → ∀ n, ∃ j ≥ n, (Φ b).1 n = (Φ a).1 j := by
    intro a b hab
    induction hab with
    | refl => exact fun n ↦ ⟨n, le_rfl, rfl⟩
    | @step b' hab' ih =>
      intro n
      let ψ := (hstep b' (Φ b').1 (Φ b').2).choose
      have hψ_mono : StrictMono ψ := (hstep b' (Φ b').1 (Φ b').2).choose_spec.choose_spec.1
      obtain ⟨j, hj_ge, hj_eq⟩ := ih (ψ n)
      exact ⟨j, (hψ_mono.id_le n).trans hj_ge, hj_eq⟩
  let d : ℕ → ℕ := fun k ↦ (Φ k).1 k
  have hd_tendsto : ∀ m : ℕ, ∀ t ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1),
      Tendsto (fun k ↦ γN (d k) t) atTop (𝓝 (y_lim m (t + ((m : ℝ) + 1)))) := by
    intro m t ht
    have hu : t + ((m : ℝ) + 1) ∈ Set.Icc 0 (2 * ((m : ℝ) + 1)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpt : Tendsto (fun j ↦ γN ((Φ (m + 1)).1 j) t) atTop
        (𝓝 (y_lim m (t + ((m : ℝ) + 1)))) := by
      simpa only [add_sub_cancel_right] using (hy_unif_m m).tendsto_at hu
    rw [Metric.tendsto_atTop] at hpt ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hpt ε hε
    refine ⟨max J (m + 1), fun k hk ↦ ?_⟩
    obtain ⟨j, hj_ge, hj_eq⟩ := hΦ_tail (m + 1) k ((le_max_right J (m + 1)).trans hk) k
    dsimp only [d]
    rw [hj_eq]
    exact hJ j (((le_max_left J (m + 1)).trans hk).trans hj_ge)
  let γ : ℝ → E := fun t ↦ y_lim (Nat.floor |t|) (t + ((Nat.floor |t| : ℝ) + 1))
  have hγ_eq_m : ∀ m : ℕ, ∀ t ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1),
      γ t = y_lim m (t + ((m : ℝ) + 1)) := by
    intro m t ht
    let m₀ : ℕ := Nat.floor |t|
    have hm₀_mem : t ∈ Set.Icc (-((m₀ : ℝ) + 1)) ((m₀ : ℝ) + 1) := by
      have hlt : |t| < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one |t|
      exact abs_le.mp hlt.le
    exact tendsto_nhds_unique (hd_tendsto m₀ t hm₀_mem) (hd_tendsto m t ht)
  have hd_ge : ∀ k, k ≤ d k := fun k ↦ (Φ k).2.id_le k
  refine ⟨γ, fun s T hT ↦ ?_, ?_, fun t ↦ ?_⟩
  · let m : ℕ := Nat.ceil (|s| + T)
    have hm_ge : |s| + T ≤ (m : ℝ) + 1 := by linarith [Nat.le_ceil (|s| + T)]
    have hs_ge_neg : 0 ≤ s + ((m : ℝ) + 1) := by linarith [(abs_le.mp (le_refl |s|)).1]
    have hsum_le : T + (s + ((m : ℝ) + 1)) ≤ 2 * ((m : ℝ) + 1) := by
      linarith [(abs_le.mp (le_refl |s|)).2]
    have hsol_s := ((hy_sol_m m).mono (by linarith) hsum_le).shift hs_ge_neg hT.le
    refine isForwardDiffInclusionSolOn_congr hsol_s hT.le fun u hu ↦ ?_
    have hsu_mem : s + u ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) :=
      ⟨by linarith [hu.1, (abs_le.mp (le_refl |s|)).1],
        by linarith [hu.2, (abs_le.mp (le_refl |s|)).2]⟩
    rw [hγ_eq_m m (s + u) hsu_mem]
    congr 1; ring
  · have hlim1 : Tendsto (fun k ↦ γN (d k) 0) atTop (𝓝 (γ 0)) := by
      simpa only [hγ_eq_m 0 0 ⟨by norm_num, by norm_num⟩] using
        hd_tendsto 0 0 ⟨by norm_num, by norm_num⟩
    have hlim2 : Tendsto (fun k ↦ γN (d k) 0) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (show Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
      let N := d k
      have hN_ge : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hd_ge k)
      have hinv_le : 1 / ((N : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h1 : dist (γN N 0) (X (τ (k_seq N))) < 1 / ((N : ℝ) + 1) := by
        dsimp only [γN]
        rw [zero_add, dist_comm, dist_eq_norm]
        have hu : ((N : ℝ) + 1) ∈ Set.Icc 0 (2 * ((N : ℝ) + 1)) := ⟨by positivity, by linarith⟩
        simpa [sub_add_cancel] using hz_approx N ((N : ℝ) + 1) hu
      have h2 : dist (X (τ (k_seq N))) x < 1 / ((N : ℝ) + 1) := hk_dist N
      linarith [dist_triangle (γN N 0) (X (τ (k_seq N))) x]
    exact tendsto_nhds_unique hlim1 hlim2
  · let m : ℕ := Nat.floor |t|
    have hm_mem : t ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) :=
      abs_le.mp (Nat.lt_floor_add_one |t|).le
    have hlim_pt : Tendsto (fun k ↦ γN (d k) t) atTop (𝓝 (γ t)) := by
      simpa only [hγ_eq_m m t hm_mem] using hd_tendsto m t hm_mem
    have hinf_lim1 : Tendsto (fun k ↦ Metric.infDist (γN (d k) t) (aptOmegaLimit X)) atTop
        (𝓝 (Metric.infDist (γ t) (aptOmegaLimit X))) :=
      ((Metric.continuous_infDist_pt (aptOmegaLimit X)).tendsto (γ t)).comp hlim_pt
    have hinf_lim0 : Tendsto (fun k ↦ Metric.infDist (γN (d k) t) (aptOmegaLimit X)) atTop (𝓝 0)
      := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
        (show Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
      filter_upwards [eventually_ge_atTop m] with k hk
      let N := d k
      have hmN : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hk.trans (hd_ge k))
      have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hd_ge k)
      have hinv_le : 1 / ((N : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hu : t + ((N : ℝ) + 1) ∈ Set.Icc 0 (2 * ((N : ℝ) + 1)) :=
        ⟨by linarith [hm_mem.1], by linarith [hm_mem.2]⟩
      have h1 := Metric.infDist_le_infDist_add_dist (x := γN N t) (y := X (τ (k_seq N) + t))
        (s := aptOmegaLimit X)
      have h2 : dist (γN N t) (X (τ (k_seq N) + t)) < 1 / ((N : ℝ) + 1) := by
        dsimp only [γN]
        rw [dist_comm, dist_eq_norm]
        have heq : (τ (k_seq N) - ((N : ℝ) + 1)) + (t + ((N : ℝ) + 1)) = τ (k_seq N) + t := by
          ring
        rw [← heq]
        exact hz_approx N (t + ((N : ℝ) + 1)) hu
      have h3 : Metric.infDist (X (τ (k_seq N) + t)) (aptOmegaLimit X) < 1 / ((N : ℝ) + 1) :=
        hk_inf N (τ (k_seq N) + t) (by linarith [hm_mem.1])
      linarith
    exact ((isClosed_aptOmegaLimit X).mem_iff_infDist_zero hne).mpr
      (tendsto_nhds_unique hinf_lim1 hinf_lim0)

private lemma isDiffInclusionInternallyChainTransitive_aptOmegaLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) {X : ℝ → E} {K : Set E}
    (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) (hAPT : IsDiffInclusionAPT H X) :
    IsDiffInclusionInternallyChainTransitive H (aptOmegaLimit X) := by
  obtain ⟨hne, _, _⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  obtain ⟨_, _, hdist_zero⟩ := tendsto_infDist_of_aptOmegaLimit_subset hK hXK Subset.rfl
  obtain ⟨R, _, hR⟩ := exists_closedBall_covering hK
  intro x hx y hy δ hδ T hT
  obtain ⟨S₁, hS₁_nn, hS₁⟩ :=
    exists_sol_in_omegaLimit_shadowing hH hK hXK hAPT (T := 2 * T) (η := δ / 2)
      (by positivity) (half_pos hδ)
  -- Construct an initial solution `γ₀` on `[0, T]` inside `aptOmegaLimit X` starting at `x`
  -- and tracking `X (s_start - T + ·)` so `γ₀ T` is within `δ / 2` of `X s_start`.
  obtain ⟨σ, hσ_top, hσ_lim⟩ := mem_aptOmegaLimit_iff.mp hx
  have hex_init : ∀ n : ℕ, ∃ (k : ℕ) (z : ℝ → E),
      max S₁ (n : ℝ) ≤ σ k ∧
      dist (X (σ k)) x < 1 / ((n : ℝ) + 1) ∧
      (∀ t ≥ σ k, Metric.infDist (X t) (aptOmegaLimit X) < 1 / ((n : ℝ) + 1)) ∧
      IsForwardDiffInclusionSolOn H T z ∧
      ∀ t ∈ Set.Icc 0 T, ‖X (σ k + t) - z t‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨S₀, _, hS₀⟩ := isDiffInclusionAPT_iff.mp hAPT T hT (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨S_d, hS_d⟩ := Metric.tendsto_atTop.mp hdist_zero (1 / ((n : ℝ) + 1)) hpos
    let M₀ : ℝ := max (max S₁ (n : ℝ)) (max S₀ S_d)
    obtain ⟨k, hk_ge, hk_dist⟩ :=
      ((hσ_top.eventually_ge_atTop M₀).and
        (hσ_lim.eventually (Metric.ball_mem_nhds x hpos))).exists
    obtain ⟨z, hz_sol, hz_approx⟩ :=
      hS₀ (σ k) (((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge)
    refine ⟨k, z, (le_max_left _ _).trans hk_ge, Metric.mem_ball.mp hk_dist, fun t ht ↦ ?_,
      hz_sol, hz_approx⟩
    have ht_Sd : S_d ≤ t := (((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge).trans ht
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hS_d t ht_Sd
  choose k_init z_init hk_init_ge hk_init_dist hk_init_inf hz_init_sol hz_init_approx using hex_init
  have hz_init_ball : ∀ n, ∀ t ∈ Set.Icc 0 T, z_init n t ∈ Metric.closedBall (0 : E) (R + 1) := by
    intro n t ht
    rw [mem_closedBall, dist_zero_right]
    have hst_nn : 0 ≤ σ (k_init n) + t := by
      linarith [(le_max_left S₁ (n : ℝ)).trans (hk_init_ge n), ht.1]
    have h1 : ‖X (σ (k_init n) + t) - z_init n t‖ < 1 :=
      (hz_init_approx n t ht).trans_le ((div_le_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    calc ‖z_init n t‖ = ‖X (σ (k_init n) + t) - (X (σ (k_init n) + t) - z_init n t)‖ := by abel_nf
      _ ≤ ‖X (σ (k_init n) + t)‖ + ‖X (σ (k_init n) + t) - z_init n t‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith [hR _ (hXK _ hst_nn)]
  have hz_init_inf : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun n ↦ Metric.infDist (z_init n t) (aptOmegaLimit X)) atTop (𝓝 0) := by
    intro t ht
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_)
      (show Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    have h1 := Metric.infDist_le_infDist_add_dist (x := z_init n t) (y := X (σ (k_init n) + t))
      (s := aptOmegaLimit X)
    have h2 : dist (z_init n t) (X (σ (k_init n) + t)) < 1 / ((n : ℝ) + 1) := by
      rw [dist_comm, dist_eq_norm]; exact hz_init_approx n t ht
    have h3 : Metric.infDist (X (σ (k_init n) + t)) (aptOmegaLimit X) < 1 / ((n : ℝ) + 1) :=
      hk_init_inf n (σ (k_init n) + t) (by linarith [ht.1])
    linarith
  obtain ⟨γ₀, φ, hφ_mono, hγ₀_sol, hγ₀_L, hγ₀_unif⟩ :=
    exists_tendstoUniformlyOn_isForwardDiffInclusionSolOn_of_tendsto_infDist hH hT
      (isCompact_closedBall (0 : E) (R + 1)) (isClosed_aptOmegaLimit X) hne
      hz_init_sol hz_init_ball hz_init_inf
  have hγ₀_0 : γ₀ 0 = x := by
    have hlim1 : Tendsto (fun j ↦ z_init (φ j) 0) atTop (𝓝 (γ₀ 0)) :=
      hγ₀_unif.tendsto_at ⟨le_rfl, hT.le⟩
    have hlim2 : Tendsto (fun j ↦ z_init (φ j) 0) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_)
        (show Tendsto (fun j : ℕ ↦ 2 * (1 / ((φ j : ℝ) + 1))) atTop (𝓝 0) by
          simpa using
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).const_mul (2 : ℝ))
      have h1 : dist (z_init (φ j) 0) (X (σ (k_init (φ j)))) < 1 / ((φ j : ℝ) + 1) := by
        rw [dist_comm, dist_eq_norm]
        simpa using hz_init_approx (φ j) 0 ⟨le_rfl, hT.le⟩
      linarith [dist_triangle (z_init (φ j) 0) (X (σ (k_init (φ j)))) x, hk_init_dist (φ j)]
    exact tendsto_nhds_unique hlim1 hlim2
  -- Pick `j` large enough that `dist (γ₀ T) (X (σ (k_init (φ j)) + T)) < δ / 2`.
  have hγ₀_T_lim : Tendsto (fun j ↦ z_init (φ j) T) atTop (𝓝 (γ₀ T)) :=
    hγ₀_unif.tendsto_at ⟨hT.le, le_rfl⟩
  have hev_zT := hγ₀_T_lim.eventually (Metric.ball_mem_nhds (γ₀ T) (by positivity : 0 < δ / 4))
  have hev_inv := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
    (gt_mem_nhds (by positivity : 0 < δ / 4))
  obtain ⟨j₀, hj₀_z, hj₀_inv⟩ := (hev_zT.and hev_inv).exists
  let s_start : ℝ := σ (k_init (φ j₀)) + T
  have hs_start_ge : S₁ ≤ s_start := by
    linarith [(le_max_left S₁ ((φ j₀ : ℝ))).trans (hk_init_ge (φ j₀))]
  have hγ₀_start : dist (γ₀ T) (X s_start) < δ / 2 := by
    have h1 : dist (γ₀ T) (z_init (φ j₀) T) < δ / 4 := Metric.mem_ball_comm.mp hj₀_z
    have h2 : dist (z_init (φ j₀) T) (X s_start) < δ / 4 := by
      rw [dist_comm, dist_eq_norm]
      exact (hz_init_approx (φ j₀) T ⟨hT.le, le_rfl⟩).trans hj₀_inv
    linarith [dist_triangle (γ₀ T) (z_init (φ j₀) T) (X s_start)]
  -- Pick `s_end ≥ s_start + T` with `dist (X s_end) y < δ / 2`.
  obtain ⟨τ_y, hτ_y_top, hτ_y_lim⟩ := mem_aptOmegaLimit_iff.mp hy
  obtain ⟨n₂, hn₂_ge, hn₂_dist⟩ :=
    ((hτ_y_top.eventually_ge_atTop (s_start + T)).and
      (hτ_y_lim.eventually (Metric.ball_mem_nhds y (half_pos hδ)))).exists
  let s_end : ℝ := τ_y n₂
  have hdiff_ge : T ≤ s_end - s_start := by linarith
  let m : ℕ := Nat.floor ((s_end - s_start) / T)
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast (one_le_div hT).mpr hdiff_ge)
  let hstep : ℝ := (s_end - s_start) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hh_ge_T : T ≤ hstep := by
    have hm_le : (m : ℝ) ≤ (s_end - s_start) / T := Nat.floor_le (div_nonneg (by linarith) hT.le)
    rw [le_div_iff₀ hm_pos]
    calc T * (m : ℝ) ≤ T * ((s_end - s_start) / T) := mul_le_mul_of_nonneg_left hm_le hT.le
      _ = s_end - s_start := mul_div_cancel₀ _ hT.ne'
  have hh_le_2T : hstep ≤ 2 * T := by
    have hlt_m1 : (s_end - s_start) / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1_le_2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge1]
    have hmul : s_end - s_start < 2 * (m : ℝ) * T :=
      (div_lt_iff₀ hT).mp (hlt_m1.trans_le hm1_le_2m)
    rw [div_le_iff₀ hm_pos]
    linarith
  -- Shadow each subinterval `[s_start + i * hstep, s_start + (i + 1) * hstep]` by a solution in
  -- `L`.
  have hex_seg : ∀ i : Fin m, ∃ α : ℝ → E,
      IsForwardDiffInclusionSolOn H hstep α ∧
      (∀ t ∈ Set.Icc 0 hstep, α t ∈ aptOmegaLimit X) ∧
      (∀ t ∈ Set.Icc 0 hstep, ‖X ((s_start + (i : ℝ) * hstep) + t) - α t‖ < δ / 2) := by
    intro i
    have hu_ge : S₁ ≤ s_start + (i : ℝ) * hstep := by
      have : 0 ≤ (i : ℝ) * hstep := mul_nonneg (Nat.cast_nonneg i.1) (by linarith)
      linarith
    obtain ⟨α, hα_sol, hα_L, hα_approx⟩ := hS₁ (s_start + (i : ℝ) * hstep) hu_ge
    exact ⟨α, hα_sol.mono (by linarith) hh_le_2T,
      fun t ht ↦ hα_L t ⟨ht.1, ht.2.trans hh_le_2T⟩,
      fun t ht ↦ hα_approx t ⟨ht.1, ht.2.trans hh_le_2T⟩⟩
  choose α hα_sol hα_L hα_approx using hex_seg
  -- Assemble the `(δ, T)`-chain of length `k = m + 1`.
  let k : ℕ := m + 1
  let p : Fin (k + 1) → E := fun i ↦
    if h0 : i.1 = 0 then x
    else if hlt : i.1 ≤ m then α ⟨i.1 - 1, by omega⟩ 0
    else y
  let τ : Fin k → ℝ := fun i ↦ if i.1 = 0 then T else hstep
  let γ : Fin k → ℝ → E := fun i ↦
    if h0 : i.1 = 0 then γ₀ else α ⟨i.1 - 1, by omega⟩
  refine ⟨k, Nat.succ_pos m, p, τ, γ, ?_, ?_, ?_, ?_⟩
  · simp [p]
  · simp [p, k]
  · intro i
    dsimp only [p]
    split_ifs with h0 hlt
    · exact hx
    · exact hα_L ⟨i.1 - 1, by omega⟩ 0 ⟨le_rfl, by linarith⟩
    · exact hy
  · intro i
    by_cases hi0 : i.1 = 0
    · have hp_cast : p i.castSucc = x := by
        dsimp only [p]
        split_ifs with h0
        · rfl
        · exact absurd hi0 (by simpa using h0)
        · exact absurd hi0 (by simpa using h0)
      have hp_succ : p i.succ = α ⟨0, hm_ge1⟩ 0 := by
        dsimp only [p]
        split_ifs with h0 hlt
        · simp at h0
        · congr 1; ext; simp [hi0]
        · exact absurd (show (i.succ : ℕ) ≤ m by simp [hi0, hm_ge1]) hlt
      have hτi : τ i = T := by
        dsimp only [τ]; split_ifs; rfl
      have hγi : γ i = γ₀ := by
        dsimp only [γ]; split_ifs; rfl
      rw [hτi, hγi, hp_cast, hp_succ]
      refine ⟨le_rfl, hγ₀_sol, hγ₀_0, hγ₀_L, ?_⟩
      have hα0_dist : dist (X s_start) (α ⟨0, hm_ge1⟩ 0) < δ / 2 := by
        rw [dist_eq_norm]
        simpa using hα_approx ⟨0, hm_ge1⟩ 0 ⟨le_rfl, by linarith⟩
      linarith [dist_triangle (γ₀ T) (X s_start) (α ⟨0, hm_ge1⟩ 0)]
    · have hi_le : i.1 ≤ m := by omega
      let idx : Fin m := ⟨i.1 - 1, by omega⟩
      have hp_cast : p i.castSucc = α idx 0 := by
        dsimp only [p, idx]
        split_ifs with h0 hlt
        · exact absurd (by simpa using h0) hi0
        · congr 1
        · exact absurd (by simpa using hi_le) hlt
      have hτi : τ i = hstep := by
        dsimp only [τ]; split_ifs; rfl
      have hγi : γ i = α idx := by
        dsimp only [γ, idx]; split_ifs; rfl
      rw [hτi, hγi, hp_cast]
      refine ⟨hh_ge_T, hα_sol idx, rfl, hα_L idx, ?_⟩
      by_cases hilast : i.1 < m
      · let idx' : Fin m := ⟨i.1, hilast⟩
        have hp_succ : p i.succ = α idx' 0 := by
          dsimp only [p]
          split_ifs with h0 hlt
          · simp at h0
          · congr 1
          · exact absurd (show (i.succ : ℕ) ≤ m by simp; omega) hlt
        rw [hp_succ]
        have htime : (s_start + (idx : ℝ) * hstep) + hstep = s_start + (idx' : ℝ) * hstep := by
          have hnat : (idx.1 : ℝ) + 1 = (idx'.1 : ℝ) := by
            have : idx.1 + 1 = idx'.1 := by dsimp only [idx, idx']; omega
            exact_mod_cast this
          calc (s_start + (idx : ℝ) * hstep) + hstep
              = s_start + ((idx.1 : ℝ) + 1) * hstep := by ring
            _ = s_start + (idx'.1 : ℝ) * hstep := by rw [hnat]
        have h1 : dist (α idx hstep) (X (s_start + (idx' : ℝ) * hstep)) < δ / 2 := by
          rw [dist_comm, dist_eq_norm, ← htime]
          exact hα_approx idx hstep ⟨by linarith, le_rfl⟩
        have h2 : dist (X (s_start + (idx' : ℝ) * hstep)) (α idx' 0) < δ / 2 := by
          rw [dist_eq_norm]
          simpa using hα_approx idx' 0 ⟨le_rfl, by linarith⟩
        linarith [dist_triangle (α idx hstep) (X (s_start + (idx' : ℝ) * hstep)) (α idx' 0)]
      · have hi_eq_m : i.1 = m := by omega
        have hp_succ : p i.succ = y := by
          have h1 : ¬ (i.succ : ℕ) = 0 := by simp
          have h2 : ¬ (i.succ : ℕ) ≤ m := by simp [hi_eq_m]
          simp only [p, h1, ↓reduceDIte, h2]
        rw [hp_succ]
        have htime : (s_start + (idx : ℝ) * hstep) + hstep = s_end := by
          have hnat : (idx.1 : ℝ) + 1 = (m : ℝ) := by
            have : idx.1 + 1 = m := by dsimp only [idx]; omega
            exact_mod_cast this
          have hmh : (m : ℝ) * hstep = s_end - s_start := by
            dsimp only [hstep]; exact mul_div_cancel₀ _ hm_pos.ne'
          calc (s_start + (idx : ℝ) * hstep) + hstep
              = s_start + ((idx.1 : ℝ) + 1) * hstep := by ring
            _ = s_start + (m : ℝ) * hstep := by rw [hnat]
            _ = s_end := by linarith
        have h1 : dist (α idx hstep) (X s_end) < δ / 2 := by
          rw [dist_comm, dist_eq_norm, ← htime]
          exact hα_approx idx hstep ⟨by linarith, le_rfl⟩
        have h2 : dist (X s_end) y < δ / 2 := Metric.mem_ball.mp hn₂_dist
        linarith [dist_triangle (α idx hstep) (X s_end) y]

/-- **Benaïm–Hofbauer–Sorin (2005) Theorem 3.6**: if `H : E → Set E` is a Marchaud map on a
finite-dimensional real normed space `E`, `X : ℝ → E` is continuous on `[0, ∞)` and stays in a
compact subset `K` for all `t ≥ 0`, and `X` is an asymptotic pseudotrajectory of
$\dot{y}(t) \in H(y(t))$, then `aptOmegaLimit X` is nonempty, compact, connected, invariant,
internally chain transitive, and attracts `X t` as `t → +∞`. -/
theorem IsDiffInclusionAPT.omegaLimit_properties
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → Set E} (hH : ODE.IsMarchaudMap H) {X : ℝ → E} {K : Set E}
    (hX_cont : ContinuousOn X (Set.Ici 0)) (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K)
    (hAPT : IsDiffInclusionAPT H X) :
    (aptOmegaLimit X).Nonempty ∧ IsCompact (aptOmegaLimit X) ∧ IsConnected (aptOmegaLimit X) ∧
      IsDiffInclusionInvariant H (aptOmegaLimit X) ∧
      IsDiffInclusionInternallyChainTransitive H (aptOmegaLimit X) ∧
      Tendsto (fun t ↦ Metric.infDist (X t) (aptOmegaLimit X)) atTop (𝓝 0) := by
  obtain ⟨hne, _, hcomp⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact hK ((eventually_ge_atTop (0 : ℝ)).mono hXK)
  refine ⟨hne, hcomp, isConnected_aptOmegaLimit_of_continuous hX_cont hK hXK,
    isDiffInclusionInvariant_aptOmegaLimit hH hK hXK hAPT,
    isDiffInclusionInternallyChainTransitive_aptOmegaLimit hH hK hXK hAPT,
    (tendsto_infDist_of_aptOmegaLimit_subset hK hXK Subset.rfl).2.2⟩

end LimitSetTheorem

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isForwardDiffInclusionSolOn_exp_neg (T : ℝ) :
    IsForwardDiffInclusionSolOn (fun x : ℝ ↦ {-x}) T (fun t ↦ Real.exp (-t)) := by
  refine isForwardDiffInclusionSolOn_iff.mpr ⟨fun t ↦ -Real.exp (-t),
    (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 T, fun t _ ↦ ?_,
    Eventually.of_forall fun s ↦ rfl⟩
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-s)) s := fun s _ ↦ by
    have hcomp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-s) * -1) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    simpa only [mul_neg, mul_one] using hcomp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 t)
  simp only [neg_zero, Real.exp_zero] at hint ⊢
  linarith

/-- Positive witness for `ProbabilityTheory.IsDiffInclusionAPT.omegaLimit_properties`: for
$H(x) = \{-x\}$ and $X(t) = e^{-t}$ on $\mathbb{R}$, $\omega(X) = \{0\}$ is nonempty, compact,
connected, invariant, internally chain transitive, and attracts $X(t)$. -/
theorem omegaLimit_properties_exp_neg_witness :
    let H : ℝ → Set ℝ := fun x ↦ {-x}
    let X : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ODE.IsMarchaudMap H ∧ IsDiffInclusionAPT H X ∧ aptOmegaLimit X = {0} ∧
      IsDiffInclusionInvariant H {0} ∧ IsDiffInclusionInternallyChainTransitive H {0} := by
  dsimp only
  have hH : ODE.IsMarchaudMap (fun x : ℝ ↦ {-x}) :=
    ODE.isMarchaudMap_singleton_of_continuous continuous_neg
  have hsol : IsForwardDiffInclusionSol (fun x : ℝ ↦ {-x}) (fun t ↦ Real.exp (-t)) :=
    isForwardDiffInclusionSol_iff.mpr fun T _ ↦ isForwardDiffInclusionSolOn_exp_neg T
  have hAPT : IsDiffInclusionAPT (fun x : ℝ ↦ {-x}) (fun t ↦ Real.exp (-t)) :=
    IsDiffInclusionAPT.of_isForwardDiffInclusionSol hsol
  have hX_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hω : aptOmegaLimit (fun t : ℝ ↦ Real.exp (-t)) = {0} := by
    ext z
    simp only [mem_aptOmegaLimit_iff, mem_singleton_iff]
    constructor
    · rintro ⟨τ, hτ_top, hτ_lim⟩
      exact tendsto_nhds_unique hτ_lim (hX_lim.comp hτ_top)
    · rintro rfl
      exact ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
        hX_lim.comp tendsto_natCast_atTop_atTop⟩
  have hXK : ∀ t ≥ (0 : ℝ), Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hprops := hAPT.omegaLimit_properties (X := fun t : ℝ ↦ Real.exp (-t)) hH
    (Real.continuous_exp.comp continuous_neg).continuousOn isCompact_Icc hXK
  rw [hω] at hprops
  exact ⟨hH, hAPT, hω, hprops.2.2.2.1, hprops.2.2.2.2.1⟩

private lemma not_solOn_const_one {T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ}
    (hsol : IsForwardDiffInclusionSolOn (fun x : ℝ ↦ {-x}) T γ)
    (hconst : ∀ t ∈ Set.Icc 0 T, γ t = 1) : False := by
  obtain ⟨v, _, hrep, hae⟩ := isForwardDiffInclusionSolOn_iff.mp hsol
  have hv_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 T → v s = (-1 : ℝ) := by
    rw [Set.uIoc_of_le hT.le]
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with s hs hs_ioc
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs_ioc.1.le, hs_ioc.2⟩
    have hmem : v s ∈ ({-(γ s)} : Set ℝ) := hs hs_icc
    simp only [mem_singleton_iff, hconst s hs_icc] at hmem
    exact hmem
  have hint_eq : ∫ s in (0 : ℝ)..T, v s = ∫ _ in (0 : ℝ)..T, (-1 : ℝ) :=
    intervalIntegral.integral_congr_ae hv_ae
  have hT_eq := hrep T ⟨hT.le, le_rfl⟩
  rw [hconst T ⟨hT.le, le_rfl⟩, hconst 0 ⟨le_rfl, hT.le⟩, hint_eq] at hT_eq
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_one] at hT_eq
  linarith

/-- Negative witness for `ProbabilityTheory.IsDiffInclusionInvariant`: `{1}` is not invariant
under $\dot{x} \in \{-x\}$ on $\mathbb{R}$. -/
theorem not_isDiffInclusionInvariant_singleton_one_neg :
    ¬ IsDiffInclusionInvariant (fun x : ℝ ↦ {-x}) ({1} : Set ℝ) := by
  intro hinv
  obtain ⟨γ, hsol, _, hmem⟩ := hinv 1 (mem_singleton 1)
  exact not_solOn_const_one zero_lt_one (hsol 0 1 zero_lt_one)
    fun t _ ↦ mem_singleton_iff.mp (hmem (0 + t))

/-- Negative witness for `ProbabilityTheory.IsDiffInclusionInternallyChainTransitive`: `{1}` is
not internally chain transitive under $\dot{x} \in \{-x\}$ on $\mathbb{R}$. -/
theorem not_isDiffInclusionInternallyChainTransitive_singleton_one_neg :
    ¬ IsDiffInclusionInternallyChainTransitive (fun x : ℝ ↦ {-x}) ({1} : Set ℝ) := by
  intro hict
  obtain ⟨k, hk, _, τ, γ, _, _, _, hseg⟩ :=
    hict 1 (mem_singleton 1) 1 (mem_singleton 1) 1 zero_lt_one 1 zero_lt_one
  obtain ⟨hτ, hsol, _, hmem, _⟩ := hseg ⟨0, hk⟩
  exact not_solOn_const_one (by linarith) hsol
    fun t ht ↦ mem_singleton_iff.mp (hmem t ht)

end Witnesses

end ProbabilityTheory
