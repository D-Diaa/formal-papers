/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Bracketing

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Law of Large Numbers for Dominated Random Continuous Functions

Shapiro–Dentcheva–Ruszczyński uniform law of large numbers (ULLN) for compactly parametrized
random continuous functions dominated by a $P$-integrable envelope under standard Lean axioms:
dominated continuity of the population expectation, local sup/inf oscillation envelopes on compact
metric balls via countable dense subsets, $L^1(P)$-bracket finiteness, Glivenko–Cantelli
convergence under pairwise independence, and random-sample-size uniform convergence.

## Main definitions

- `PaperLib.ProbabilityTheory.localUpperEnvelope`,
  `PaperLib.ProbabilityTheory.localLowerEnvelope`: local sup/inf oscillation envelopes over
  $K \cap B(c, r)$.

## Main results

- `PaperLib.ProbabilityTheory.continuousOn_integral_of_dominated_compact`: continuity on $K$ of
  the expectation functional $x \mapsto \int F(x, a)\,\mathrm{d}P(a)$ under dominated convergence.
- `PaperLib.ProbabilityTheory.exists_countable_dense_localEnvelope_eq`,
  `PaperLib.ProbabilityTheory.integrable_localUpperEnvelope`,
  `PaperLib.ProbabilityTheory.integrable_localLowerEnvelope`,
  `PaperLib.ProbabilityTheory.tendsto_localEnvelope_sub_zero`,
  `PaperLib.ProbabilityTheory.tendsto_integral_localEnvelope_sub_zero`,
  `PaperLib.ProbabilityTheory.exists_isL1Bracket_localEnvelope`: countable dense reduction,
  $L^1(P)$ integrability, vanishing $L^1(P)$ gap, and local $L^1(P)$ brackets.
- `PaperLib.ProbabilityTheory.exists_isBracketingCover_of_compact_continuous_dominated`,
  `PaperLib.ProbabilityTheory.bracketingNumber_lt_top_of_compact_continuous_dominated`,
  `PaperLib.ProbabilityTheory.isGlivenkoCantelliAlong_of_compact_continuous_dominated`,
  `PaperLib.ProbabilityTheory.isGlivenkoCantelli_of_compact_continuous_dominated`, and in
  `PaperLib.ProbabilityTheory`:
  `ae_tendsto_sSup_abs_empiricalExpectation_sub_integral_of_compact_dominated`,
  `PaperLib.ProbabilityTheory.ae_tendsto_sSup_abs_avg_sub_integral_of_tendsto_atTop`: finite
  $L^1(P)$ bracketing covers and almost-sure uniform laws of large numbers for fixed and random
  sample sizes tending to infinity.

## References

* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming: Modeling and
  Theory*, MPS-SIAM Series on Optimization 9, SIAM, 2009, Ch. 7, Theorem 7.48.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, Ch. 2.

## Tags

empirical process, uniform law of large numbers, bracketing, Glivenko–Cantelli, dominated
convergence
-/

public section
noncomputable section

namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory Set
open _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

/-! ### Continuity of Dominated Parametric Integrals -/

section DominatedContinuity

/-- Under $P$-almost everywhere continuity on $K$, $P$-a.e. measurability, and domination by a
$P$-integrable envelope $M$, the expectation $x \mapsto \int F(x, a)\,\mathrm{d}P(a)$ is
continuous on $K$. -/
theorem continuousOn_integral_of_dominated_compact {E α : Type*}
    [TopologicalSpace E] [FirstCountableTopology E] [MeasurableSpace α]
    {P : Measure α} {K : Set E} {F : E → α → ℝ} {M : α → ℝ}
    (hM : Integrable M P) (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) :
    ContinuousOn (fun x ↦ ∫ a, F x a ∂P) K :=
  continuousOn_of_dominated (fun x hx ↦ (hmeas x hx).aestronglyMeasurable)
    (fun x hx ↦ (hdom x hx).mono fun _ ha ↦ by simpa only [Real.norm_eq_abs] using ha)
    hM hcont

end DominatedContinuity

/-! ### Local Oscillation Envelopes and Countable Dense Reduction -/

section OscillationEnvelope

variable {E α : Type*} [PseudoMetricSpace E]

/-- Local upper envelope $\sup_{x \in K \cap B(c, r)} F(x, a)$ of a parametrized integrand over
the intersection of $K$ with the open ball $B(c, r)$. -/
@[expose] def localUpperEnvelope (F : E → α → ℝ) (K : Set E) (c : E) (r : ℝ) (a : α) : ℝ :=
  sSup ((fun x ↦ F x a) '' (K ∩ Metric.ball c r))

/-- Definitional expansion of `localUpperEnvelope`. -/
lemma localUpperEnvelope_def (F : E → α → ℝ) (K : Set E) (c : E) (r : ℝ) (a : α) :
    localUpperEnvelope F K c r a = sSup ((fun x ↦ F x a) '' (K ∩ Metric.ball c r)) := rfl

/-- Local lower envelope $\inf_{x \in K \cap B(c, r)} F(x, a)$ of a parametrized integrand over
the intersection of $K$ with the open ball $B(c, r)$. -/
@[expose] def localLowerEnvelope (F : E → α → ℝ) (K : Set E) (c : E) (r : ℝ) (a : α) : ℝ :=
  sInf ((fun x ↦ F x a) '' (K ∩ Metric.ball c r))

/-- Definitional expansion of `localLowerEnvelope`. -/
lemma localLowerEnvelope_def (F : E → α → ℝ) (K : Set E) (c : E) (r : ℝ) (a : α) :
    localLowerEnvelope F K c r a = sInf ((fun x ↦ F x a) '' (K ∩ Metric.ball c r)) := rfl

private lemma bddAbove_image_inter_ball {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (c : E) (r : ℝ) (a : α) :
    BddAbove ((fun x ↦ F x a) '' (K ∩ Metric.ball c r)) :=
  (hK.image_of_continuousOn (hcont a)).bddAbove.mono (image_mono inter_subset_left)

private lemma bddBelow_image_inter_ball {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (c : E) (r : ℝ) (a : α) :
    BddBelow ((fun x ↦ F x a) '' (K ∩ Metric.ball c r)) :=
  (hK.image_of_continuousOn (hcont a)).bddBelow.mono (image_mono inter_subset_left)

/-- Pointwise upper bound $F(x, a) \le u_{c, r}(a)$ for all $x \in K \cap B(c, r)$ when $K$ is
compact and $F(\cdot, a)$ is continuous on $K$. -/
theorem le_localUpperEnvelope {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) {c x : E} {r : ℝ}
    (hx : x ∈ K ∩ Metric.ball c r) (a : α) :
    F x a ≤ localUpperEnvelope F K c r a :=
  le_csSup (bddAbove_image_inter_ball hK hcont c r a) ⟨x, hx, rfl⟩

/-- Pointwise lower bound $l_{c, r}(a) \le F(x, a)$ for all $x \in K \cap B(c, r)$ when $K$ is
compact and $F(\cdot, a)$ is continuous on $K$. -/
theorem localLowerEnvelope_le {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) {c x : E} {r : ℝ}
    (hx : x ∈ K ∩ Metric.ball c r) (a : α) :
    localLowerEnvelope F K c r a ≤ F x a :=
  csInf_le (bddBelow_image_inter_ball hK hcont c r a) ⟨x, hx, rfl⟩

/-- Pointwise ordering $l_{c, r}(a) \le u_{c, r}(a)$ whenever $c \in K$ and $r > 0$. -/
theorem localLowerEnvelope_le_localUpperEnvelope {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) {c : E} (hc : c ∈ K) {r : ℝ} (hr : 0 < r)
    (a : α) : localLowerEnvelope F K c r a ≤ localUpperEnvelope F K c r a :=
  (localLowerEnvelope_le hK hcont ⟨hc, Metric.mem_ball_self hr⟩ a).trans
    (le_localUpperEnvelope hK hcont ⟨hc, Metric.mem_ball_self hr⟩ a)

/-- Every parameter $x \in K \cap B(c, r)$ maps into the pointwise bracket
$[l_{c, r}, u_{c, r}]$. -/
theorem mem_functionBracket_localEnvelope {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) {c x : E} {r : ℝ}
    (hx : x ∈ K ∩ Metric.ball c r) :
    F x ∈ functionBracket (localLowerEnvelope F K c r) (localUpperEnvelope F K c r) :=
  fun a ↦ ⟨localLowerEnvelope_le hK hcont hx a, le_localUpperEnvelope hK hcont hx a⟩

/-- On any compact set $K$ in a pseudometric space, $K \cap B(c, r)$ ($c \in K$, $r > 0$) admits
a countable nonempty dense subset $D \subseteq K \cap B(c, r)$ over which `localUpperEnvelope`
and `localLowerEnvelope` agree with countable `iSup` and `iInf` for every $a \in \alpha$. -/
theorem exists_countable_dense_localEnvelope_eq {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) {c : E} (hc : c ∈ K) {r : ℝ} (hr : 0 < r) :
    ∃ D : Set E, D ⊆ K ∩ Metric.ball c r ∧ D.Nonempty ∧ D.Countable ∧
      K ∩ Metric.ball c r ⊆ closure D ∧
      (∀ a, localUpperEnvelope F K c r a = ⨆ d : D, F d.1 a) ∧
      (∀ a, localLowerEnvelope F K c r a = ⨅ d : D, F d.1 a) := by
  have hS_sep : TopologicalSpace.IsSeparable (K ∩ Metric.ball c r) :=
    hK.isSeparable.mono inter_subset_left
  obtain ⟨D, hDS, hD_count, hSD⟩ := hS_sep.exists_countable_dense_subset
  have hD_ne : D.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty.mp h_empty, closure_empty] at hSD
    exact hSD ⟨hc, Metric.mem_ball_self hr⟩
  have : Nonempty D := hD_ne.to_subtype
  have h_range_eq : ∀ a, range (fun d : D ↦ F d.1 a) = (fun x ↦ F x a) '' D := fun a ↦ by
    ext y; simp
  refine ⟨D, hDS, hD_ne, hD_count, hSD, fun a ↦ ?_, fun a ↦ ?_⟩
  · have h_above : BddAbove (range (fun d : D ↦ F d.1 a)) := by
      rw [h_range_eq a]
      exact (bddAbove_image_inter_ball hK hcont c r a).mono (image_mono hDS)
    rw [localUpperEnvelope_def]
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨c, hc, Metric.mem_ball_self hr⟩) ?_) ?_
    · rintro _ ⟨x, hxS, rfl⟩
      have hne_nhds : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hSD hxS)
      have htend : Tendsto (fun y ↦ F y a) (𝓝[D] x) (𝓝 (F x a)) :=
        (hcont a x hxS.1).mono_left (nhdsWithin_mono x (hDS.trans inter_subset_left))
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hyD ↦
        le_ciSup h_above ⟨y, hyD⟩)
    · refine ciSup_le fun d ↦ ?_
      exact le_csSup (bddAbove_image_inter_ball hK hcont c r a) ⟨d.1, hDS d.2, rfl⟩
  · have h_below : BddBelow (range (fun d : D ↦ F d.1 a)) := by
      rw [h_range_eq a]
      exact (bddBelow_image_inter_ball hK hcont c r a).mono (image_mono hDS)
    rw [localLowerEnvelope_def]
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ ⟨c, hc, Metric.mem_ball_self hr⟩) ?_)
    · refine le_ciInf fun d ↦ ?_
      exact csInf_le (bddBelow_image_inter_ball hK hcont c r a) ⟨d.1, hDS d.2, rfl⟩
    · rintro _ ⟨x, hxS, rfl⟩
      have hne_nhds : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hSD hxS)
      have htend : Tendsto (fun y ↦ F y a) (𝓝[D] x) (𝓝 (F x a)) :=
        (hcont a x hxS.1).mono_left (nhdsWithin_mono x (hDS.trans inter_subset_left))
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hyD ↦
        ciInf_le h_below ⟨y, hyD⟩)

private lemma ae_abs_localEnvelopes_le [MeasurableSpace α] {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {c : E} (hc : c ∈ K) {r : ℝ} (hr : 0 < r) :
    AEMeasurable (localUpperEnvelope F K c r) P ∧
      AEMeasurable (localLowerEnvelope F K c r) P ∧
      (∀ᵐ a ∂P, |localUpperEnvelope F K c r a| ≤ M a) ∧
      (∀ᵐ a ∂P, |localLowerEnvelope F K c r a| ≤ M a) := by
  obtain ⟨D, hDS, ⟨d₀, hd₀⟩, hD_count, _, hu_eq, hl_eq⟩ :=
    exists_countable_dense_localEnvelope_eq hK hcont hc hr
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := ⟨⟨d₀, hd₀⟩⟩
  have hu_meas : AEMeasurable (localUpperEnvelope F K c r) P := by
    have : localUpperEnvelope F K c r = fun a ↦ ⨆ d : D, F d.1 a := funext hu_eq
    rw [this]
    exact AEMeasurable.iSup fun d ↦ hmeas d.1 (hDS d.2).1
  have hl_meas : AEMeasurable (localLowerEnvelope F K c r) P := by
    have : localLowerEnvelope F K c r = fun a ↦ ⨅ d : D, F d.1 a := funext hl_eq
    rw [this]
    exact AEMeasurable.iInf fun d ↦ hmeas d.1 (hDS d.2).1
  have hdom_D : ∀ᵐ a ∂P, ∀ d ∈ D, |F d a| ≤ M a :=
    (ae_ball_iff hD_count).mpr fun d hd ↦ hdom d (hDS hd).1
  have hu_dom : ∀ᵐ a ∂P, |localUpperEnvelope F K c r a| ≤ M a := by
    filter_upwards [hdom_D] with a ha
    have h_above : BddAbove (range (fun d : D ↦ F d.1 a)) :=
      ⟨M a, by rintro _ ⟨d, rfl⟩; exact (abs_le.mp (ha d.1 d.2)).2⟩
    rw [hu_eq a]
    refine abs_le.mpr ⟨?_, ciSup_le fun d ↦ (abs_le.mp (ha d.1 d.2)).2⟩
    exact (abs_le.mp (ha d₀ hd₀)).1.trans (le_ciSup h_above ⟨d₀, hd₀⟩)
  have hl_dom : ∀ᵐ a ∂P, |localLowerEnvelope F K c r a| ≤ M a := by
    filter_upwards [hdom_D] with a ha
    have h_below : BddBelow (range (fun d : D ↦ F d.1 a)) :=
      ⟨-M a, by rintro _ ⟨d, rfl⟩; exact (abs_le.mp (ha d.1 d.2)).1⟩
    rw [hl_eq a]
    refine abs_le.mpr ⟨le_ciInf fun d ↦ (abs_le.mp (ha d.1 d.2)).1, ?_⟩
    exact (ciInf_le h_below ⟨d₀, hd₀⟩).trans (abs_le.mp (ha d₀ hd₀)).2
  exact ⟨hu_meas, hl_meas, hu_dom, hl_dom⟩

/-- Integrability of `localUpperEnvelope F K c r` against $P$ for compact $K$, continuous
$F(\cdot, a)$, $P$-a.e. measurable $F(x, \cdot)$, and $P$-integrable envelope $M$. -/
theorem integrable_localUpperEnvelope [MeasurableSpace α] {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {c : E} (hc : c ∈ K) {r : ℝ} (hr : 0 < r) :
    Integrable (localUpperEnvelope F K c r) P :=
  let ⟨hu_meas, _, hu_dom, _⟩ := ae_abs_localEnvelopes_le hK hcont hmeas hdom hc hr
  hM.mono' hu_meas.aestronglyMeasurable
    (hu_dom.mono fun _ ha ↦ by simpa [Real.norm_eq_abs] using ha)

/-- Integrability of `localLowerEnvelope F K c r` against $P$ for compact $K$, continuous
$F(\cdot, a)$, $P$-a.e. measurable $F(x, \cdot)$, and $P$-integrable envelope $M$. -/
theorem integrable_localLowerEnvelope [MeasurableSpace α] {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {c : E} (hc : c ∈ K) {r : ℝ} (hr : 0 < r) :
    Integrable (localLowerEnvelope F K c r) P :=
  let ⟨_, hl_meas, _, hl_dom⟩ := ae_abs_localEnvelopes_le hK hcont hmeas hdom hc hr
  hM.mono' hl_meas.aestronglyMeasurable
    (hl_dom.mono fun _ ha ↦ by simpa [Real.norm_eq_abs] using ha)

/-- Pointwise vanishing of the local oscillation width $u_{c, 1/(k+1)}(a) - l_{c, 1/(k+1)}(a) \to 0$
as $k \to \infty$ for every $a \in \alpha$ by continuity of $F(\cdot, a)$ on $K$ at $c$. -/
theorem tendsto_localEnvelope_sub_zero {K : Set E} (hK : IsCompact K) {F : E → α → ℝ}
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) {c : E} (hc : c ∈ K) (a : α) :
    Tendsto (fun k : ℕ ↦
      localUpperEnvelope F K c ((1 : ℝ) / ((k : ℝ) + 1)) a -
        localLowerEnvelope F K c ((1 : ℝ) / ((k : ℝ) + 1)) a)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hcont a c hc) (η / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  let rk : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have hrk_pos : 0 < rk := by dsimp [rk]; positivity
  have hrk_lt : rk < δ := by
    have hk_le : rk ≤ 1 / ((N : ℝ) + 1) := by
      dsimp [rk]
      gcongr
    exact hk_le.trans_lt hN
  have hS_ne : (K ∩ Metric.ball c rk).Nonempty := ⟨c, hc, Metric.mem_ball_self hrk_pos⟩
  have hu_le : localUpperEnvelope F K c rk a ≤ F c a + η / 3 := by
    rw [localUpperEnvelope_def]
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hdist := hδ_ball hx.1 (hx.2.trans hrk_lt)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hl_ge : F c a - η / 3 ≤ localLowerEnvelope F K c rk a := by
    rw [localLowerEnvelope_def]
    refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hdist := hδ_ball hx.1 (hx.2.trans hrk_lt)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have h_nn : 0 ≤ localUpperEnvelope F K c rk a - localLowerEnvelope F K c rk a :=
    sub_nonneg.mpr (localLowerEnvelope_le_localUpperEnvelope hK hcont hc hrk_pos a)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn]
  linarith

/-- Dominated convergence for the local oscillation integral:
$\int (u_{c, 1/(k+1)} - l_{c, 1/(k+1)})\,\mathrm{d}P \to 0$ as $k \to \infty$. -/
theorem tendsto_integral_localEnvelope_sub_zero [MeasurableSpace α] {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {c : E} (hc : c ∈ K) :
    Tendsto (fun k : ℕ ↦ ∫ a,
      (localUpperEnvelope F K c ((1 : ℝ) / ((k : ℝ) + 1)) a -
        localLowerEnvelope F K c ((1 : ℝ) / ((k : ℝ) + 1)) a) ∂P)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have htend := tendsto_integral_of_dominated_convergence (fun a ↦ 2 * |M a|)
    (fun k ↦ ((integrable_localUpperEnvelope hK hM hcont hmeas hdom hc (hr_pos k)).sub
      (integrable_localLowerEnvelope hK hM hcont hmeas hdom hc (hr_pos k))).aestronglyMeasurable)
    (hM.abs.const_mul 2)
    (fun k ↦ by
      obtain ⟨_, _, hu_dom, hl_dom⟩ := ae_abs_localEnvelopes_le hK hcont hmeas hdom hc (hr_pos k)
      filter_upwards [hu_dom, hl_dom] with a hua hla
      rw [Real.norm_eq_abs]
      calc |localUpperEnvelope F K c (r k) a - localLowerEnvelope F K c (r k) a|
        _ ≤ |localUpperEnvelope F K c (r k) a| + |localLowerEnvelope F K c (r k) a| :=
          abs_sub _ _
        _ ≤ M a + M a := add_le_add hua hla
        _ ≤ |M a| + |M a| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = 2 * |M a| := by ring)
    (ae_of_all P (tendsto_localEnvelope_sub_zero hK hcont hc))
  simpa [r] using htend

/-- Local $L^1(P)$ $\varepsilon$-bracket existence around every $c \in K$: for every
$\varepsilon > 0$ and $c \in K$, there exists $r > 0$ such that
$(l_{c, r}, u_{c, r})$ is an $L^1(P)$ $\varepsilon$-bracket covering
$\{F(x, \cdot) : x \in K \cap B(c, r)\}$. -/
theorem exists_isL1Bracket_localEnvelope [MeasurableSpace α] {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {c : E} (hc : c ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, IsL1Bracket P ε (localLowerEnvelope F K c r) (localUpperEnvelope F K c r) ∧
      ∀ x ∈ K ∩ Metric.ball c r,
        F x ∈ functionBracket (localLowerEnvelope F K c r) (localUpperEnvelope F K c r) := by
  have htend := tendsto_integral_localEnvelope_sub_zero hK hM hcont hmeas hdom hc
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  let r : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ⟨integrable_localLowerEnvelope hK hM hcont hmeas hdom hc hr,
    integrable_localUpperEnvelope hK hM hcont hmeas hdom hc hr,
    localLowerEnvelope_le_localUpperEnvelope hK hcont hc hr, hk.le⟩,
    fun x hx ↦ mem_functionBracket_localEnvelope hK hcont hx⟩

end OscillationEnvelope

/-! ### Compact Bracketing Finiteness and Uniform Law of Large Numbers -/

section UniformLaw

variable {E α : Type*} [PseudoMetricSpace E] [MeasurableSpace α]

/-- Existence of a finite $L^1(P)$ $\varepsilon$-bracketing cover of $\{F(x, \cdot) : x \in K\}$
for every $\varepsilon > 0$ when $K$ is compact, $F(\cdot, a)$ is continuous on $K$, and
$F(x, \cdot)$ is $P$-a.e. measurable and $P$-a.e. dominated by $M \in L^1(P)$. -/
theorem exists_isBracketingCover_of_compact_continuous_dominated {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, IsBracketingCover P ε (F '' K) B := by
  classical
  have hloc : ∀ c : K, ∃ r > 0,
      IsL1Bracket P ε (localLowerEnvelope F K c.1 r) (localUpperEnvelope F K c.1 r) ∧
      ∀ x ∈ K ∩ Metric.ball c.1 r,
        F x ∈ functionBracket (localLowerEnvelope F K c.1 r) (localUpperEnvelope F K c.1 r) :=
    fun c ↦ exists_isL1Bracket_localEnvelope hK hM hcont hmeas hdom c.2 hε
  let r : K → ℝ := fun c ↦ Classical.choose (hloc c)
  have hr_spec : ∀ c : K, 0 < r c ∧
      IsL1Bracket P ε (localLowerEnvelope F K c.1 (r c)) (localUpperEnvelope F K c.1 (r c)) ∧
      ∀ x ∈ K ∩ Metric.ball c.1 (r c), F x ∈ functionBracket
        (localLowerEnvelope F K c.1 (r c)) (localUpperEnvelope F K c.1 (r c)) :=
    fun c ↦ Classical.choose_spec (hloc c)
  have hsub : K ⊆ ⋃ c : K, Metric.ball c.1 (r c) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_spec ⟨x, hx⟩).1⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c : K ↦ Metric.ball c.1 (r c))
    (fun _ ↦ Metric.isOpen_ball) hsub
  refine ⟨t.image fun c ↦ (localLowerEnvelope F K c.1 (r c), localUpperEnvelope F K c.1 (r c)),
    ?_, ?_⟩
  · intro p hp
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hr_spec c).2.1
  · rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht hxK)
    exact ⟨(localLowerEnvelope F K c.1 (r c), localUpperEnvelope F K c.1 (r c)),
      Finset.mem_image_of_mem _ hct, (hr_spec c).2.2 x ⟨hxK, hxc⟩⟩

/-- Finiteness of the $L^1(P)$ bracketing number $N_{[\,]}(\varepsilon, F(K), L^1(P)) < \top$
for every $\varepsilon > 0$ under compact parametrization, continuity in the parameter, and
domination by an $L^1(P)$ envelope. -/
theorem bracketingNumber_lt_top_of_compact_continuous_dominated {P : Measure α} {K : Set E}
    (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε (F '' K) < ⊤ :=
  bracketingNumber_lt_top_iff.mpr
    (exists_isBracketingCover_of_compact_continuous_dominated hK hM hcont hmeas hdom hε)

/-- Glivenko–Cantelli convergence of $F(K)$ along any pairwise independent sequence $(X_n)$ with
common pushforward law $P$, under compact parametrization, parameter continuity, and $L^1(P)$
domination. -/
theorem isGlivenkoCantelliAlong_of_compact_continuous_dominated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure α} {K : Set E} (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ}
    (hM : Integrable M P) (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (F x) P) (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a)
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P (F '' K) μ X :=
  isGlivenkoCantelliAlong_of_bracketingNumber_lt_top
    (by rintro _ ⟨x, hx, rfl⟩; exact hmeas x hx)
    (fun _ hε ↦ bracketingNumber_lt_top_of_compact_continuous_dominated hK hM hcont hmeas hdom hε)
    hX hmap hindep

/-- Product-space $P$-Glivenko–Cantelli property of $F(K)$ on $(\alpha^{\mathbb{N}},
P^{\otimes \mathbb{N}})$ under compact parametrization, parameter continuity, and $L^1(P)$
domination. -/
theorem isGlivenkoCantelli_of_compact_continuous_dominated (P : Measure α) [IsProbabilityMeasure P]
    {K : Set E} (hK : IsCompact K) {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) :
    IsGlivenkoCantelli P (F '' K) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (by rintro _ ⟨x, hx, rfl⟩; exact hmeas x hx)
    fun _ hε ↦ bracketingNumber_lt_top_of_compact_continuous_dominated hK hM hcont hmeas hdom hε

/-- **Uniform Law of Large Numbers (ULLN)** for compactly parametrized continuous functions
dominated by a $P$-integrable envelope, along pairwise independent identically distributed samples
with common pushforward law $P$. -/
theorem ae_tendsto_sSup_abs_empiricalExpectation_sub_integral_of_compact_dominated
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} {K : Set E} (hK : IsCompact K)
    {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun x ↦
      |empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) (F x) - ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) := by
  have hgc := isGlivenkoCantelliAlong_iff.mp
    (isGlivenkoCantelliAlong_of_compact_continuous_dominated
      hK hM hcont hmeas hdom hX hmap hindep)
  filter_upwards [hgc] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [empiricalSupDiscrepancy_def, Set.image_image]

/-- Random-sample-size corollary of the Uniform Law of Large Numbers: if $N_k(\omega) \to \infty$
$\mu$-almost surely, then the uniform discrepancy at sample size $N_k(\omega)$ converges to $0$
$\mu$-almost surely. -/
theorem ae_tendsto_sSup_abs_avg_sub_integral_of_tendsto_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} {K : Set E} (hK : IsCompact K)
    {F : E → α → ℝ} {M : α → ℝ} (hM : Integrable M P)
    (hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K) (hmeas : ∀ x ∈ K, AEMeasurable (F x) P)
    (hdom : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    {N : Ω → ℕ → ℕ} (hN : ∀ᵐ ω ∂μ, Tendsto (N ω) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ sSup ((fun x ↦
      |(N ω k : ℝ)⁻¹ * (∑ i ∈ Finset.range (N ω k), F x (X i ω)) - ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_sSup_abs_empiricalExpectation_sub_integral_of_compact_dominated
    hK hM hcont hmeas hdom hX hmap hindep, hN] with ω hω_ulln hω_N
  have hN_sub : Tendsto (fun k ↦ N ω k - 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (tendsto_atTop.mp hω_N (b + 1)).mono fun _ hk ↦ by omega
  refine (hω_ulln.comp hN_sub).congr' ((tendsto_atTop.mp hω_N 1).mono fun k hk ↦ ?_)
  have hk_eq : (N ω k - 1) + 1 = N ω k := by omega
  refine congrArg (fun g : E → ℝ ↦ sSup (g '' K)) (funext fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [empiricalExpectation_def, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ F x (X i ω)), hk_eq]

end UniformLaw

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma mem_Icc_zero_one_of_le_one_div_four_mul {k : ℕ} {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1 / (4 * ((k : ℝ) + 1))) : z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hz0, hz1.trans (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])⟩

private theorem ulln_linear_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ := fun x a ↦ x * a
    let M : ℝ → ℝ := fun a ↦ |a|
    IsProbabilityMeasure P ∧ IsCompact K ∧ K.Nontrivial ∧ (F '' K).Nontrivial ∧
      Integrable M P ∧ (∀ a, ContinuousOn (fun x ↦ F x a) K) ∧
      (∀ x ∈ K, AEMeasurable (F x) P) ∧ (∀ x ∈ K, ∀ a, |F x a| ≤ M a) ∧
      ContinuousOn (fun x ↦ ∫ a, F x a ∂P) K ∧
      (∀ ε > 0, bracketingNumber P ε (F '' K) < ⊤) ∧
      IsGlivenkoCantelli P (F '' K) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), Tendsto (fun n : ℕ ↦ sSup ((fun x ↦
        |empiricalExpectation (fun k : Fin (n + 1) ↦ ω k) (F x) - ∫ a, F x a ∂P|) '' K))
        atTop (𝓝 0) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let F : ℝ → ℝ → ℝ := fun x a ↦ x * a
  let M : ℝ → ℝ := fun a ↦ |a|
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_volume_restrict_Icc
  have hK : IsCompact K := isCompact_Icc
  have hK_nt : K.Nontrivial := ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  have hFK_nt : (F '' K).Nontrivial :=
    ⟨F 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, F 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun h ↦ by
      have h1 := congrFun h 1; norm_num [F] at h1⟩
  have hM : Integrable M P :=
    (continuous_abs.continuousOn.integrableOn_Icc : IntegrableOn M (Set.Icc (0 : ℝ) 1) volume)
  have hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K := fun a ↦
    (continuous_id.mul continuous_const).continuousOn
  have hmeas : ∀ x ∈ K, AEMeasurable (F x) P := fun x _ ↦
    (continuous_const.mul continuous_id).measurable.aemeasurable
  have hdom : ∀ x ∈ K, ∀ a, |F x a| ≤ M a := fun x hx a ↦ by
    rw [show F x a = x * a from rfl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg a)
      (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hdom_ae : ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a := fun x hx ↦ ae_of_all P (hdom x hx)
  refine ⟨hP, hK, hK_nt, hFK_nt, hM, hcont, hmeas, hdom, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_integral_of_dominated_compact hM (ae_of_all P hcont) hmeas hdom_ae
  · exact fun _ hε ↦
      bracketingNumber_lt_top_of_compact_continuous_dominated hK hM hcont hmeas hdom_ae hε
  · exact isGlivenkoCantelli_of_compact_continuous_dominated P hK hM hcont hmeas hdom_ae
  · refine (isGlivenkoCantelli_iff.mp
      (isGlivenkoCantelli_of_compact_continuous_dominated
        P hK hM hcont hmeas hdom_ae)).mono fun ω hω ↦ hω.congr fun n ↦ ?_
    rw [empiricalSupDiscrepancy_def, Set.image_image]

private lemma cos_ge_half_of_floor_fract_eq {n : ℕ} (y : Fin (n + 1) → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂)
    (hfloor : ∀ i, ⌊(8 : ℝ) * Int.fract ((k₁ : ℝ) * y i)⌋₊ =
      ⌊(8 : ℝ) * Int.fract ((k₂ : ℝ) * y i)⌋₊) :
    ∀ i : Fin (n + 1), (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * ((k₂ - k₁ : ℕ) : ℝ) * y i) := by
  intro i
  let b : ℕ := ⌊(8 : ℝ) * Int.fract ((k₁ : ℝ) * y i)⌋₊
  have hb₁ : (b : ℝ) ≤ (8 : ℝ) * Int.fract ((k₁ : ℝ) * y i) ∧
      (8 : ℝ) * Int.fract ((k₁ : ℝ) * y i) < (b : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (by positivity) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hb₂ : (b : ℝ) ≤ (8 : ℝ) * Int.fract ((k₂ : ℝ) * y i) ∧
      (8 : ℝ) * Int.fract ((k₂ : ℝ) * y i) < (b : ℝ) + 1 := by
    dsimp [b]
    rw [hfloor i]
    exact ⟨Nat.floor_le (mul_nonneg (by positivity) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hdiff_fract : |Int.fract ((k₂ : ℝ) * y i) - Int.fract ((k₁ : ℝ) * y i)| < 1 / 8 := by
    have hq : (8 : ℝ) * |Int.fract ((k₂ : ℝ) * y i) - Int.fract ((k₁ : ℝ) * y i)| < 1 := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 8), ← abs_mul, mul_sub]
      exact abs_lt.mpr ⟨by linarith [hb₁.2, hb₂.1], by linarith [hb₁.1, hb₂.2]⟩
    linarith
  let z : ℤ := ⌊(k₂ : ℝ) * y i⌋ - ⌊(k₁ : ℝ) * y i⌋
  have hm_cast : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub h12.le
  have hid : 2 * Real.pi * ((k₂ - k₁ : ℕ) : ℝ) * y i - (z : ℝ) * (2 * Real.pi) =
      2 * Real.pi * (Int.fract ((k₂ : ℝ) * y i) - Int.fract ((k₁ : ℝ) * y i)) := by
    rw [hm_cast]
    simp only [z, Int.cast_sub, Int.fract]
    ring
  have htheta_abs : |2 * Real.pi * ((k₂ - k₁ : ℕ) : ℝ) * y i - (z : ℝ) * (2 * Real.pi)| ≤
      Real.pi / 3 := by
    rw [hid, abs_mul, abs_of_pos (by positivity)]
    calc 2 * Real.pi * |Int.fract ((k₂ : ℝ) * y i) - Int.fract ((k₁ : ℝ) * y i)|
      _ ≤ 2 * Real.pi * (1 / 8) := mul_le_mul_of_nonneg_left hdiff_fract.le (by positivity)
      _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have hcos_eq : Real.cos (2 * Real.pi * ((k₂ - k₁ : ℕ) : ℝ) * y i) =
      Real.cos |2 * Real.pi * ((k₂ - k₁ : ℕ) : ℝ) * y i - (z : ℝ) * (2 * Real.pi)| := by
    rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
  rw [hcos_eq, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) htheta_abs

private lemma exists_nat_pos_cos_ge_half {n : ℕ} (y : Fin (n + 1) → ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : Fin (n + 1), (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * (m : ℝ) * y i) := by
  let Q : ℕ := 8
  let box : Fin (Q ^ (n + 1) + 1) → (Fin (n + 1) → Fin Q) := fun k i ↦
    ⟨⌊(Q : ℝ) * Int.fract ((k : ℝ) * y i)⌋₊, by
      have h0 : 0 ≤ (Q : ℝ) * Int.fract ((k : ℝ) * y i) :=
        mul_nonneg (by positivity) (Int.fract_nonneg _)
      have hlt : (Q : ℝ) * Int.fract ((k : ℝ) * y i) < Q := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) (by positivity : (0 : ℝ) < Q)
      exact (Nat.floor_lt h0).mpr hlt⟩
  have hcard : Fintype.card (Fin (n + 1) → Fin Q) < Fintype.card (Fin (Q ^ (n + 1) + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨k₁, k₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
  · refine ⟨(k₂ : ℕ) - (k₁ : ℕ), Nat.sub_pos_of_lt h12,
      cos_ge_half_of_floor_fract_eq y h12 fun i ↦ ?_⟩
    simpa [box, Q] using congrArg (fun f ↦ (f i : ℕ)) hbox
  · refine ⟨(k₁ : ℕ) - (k₂ : ℕ), Nat.sub_pos_of_lt h21,
      cos_ge_half_of_floor_fract_eq y h21 fun i ↦ ?_⟩
    simpa [box, Q] using (congrArg (fun f ↦ (f i : ℕ)) hbox).symm

private lemma integral_Icc_zero_one_cos_two_pi_mul {m : ℕ} (hm : 0 < m) :
    ∫ a in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * (m : ℝ) * a) = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let c : ℝ := 2 * Real.pi * (m : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Nat.cast_ne_zero.mpr hm.ne')
  let g : ℝ → ℝ := fun a ↦ Real.sin (c * a) / c
  have hg : ∀ a ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (Real.cos (c * a)) a := fun a _ ↦ by
    have hd : HasDerivAt (fun t ↦ Real.sin (c * t)) (Real.cos (c * a) * c) a :=
      (Real.hasDerivAt_sin (c * a)).comp a (by simpa using (hasDerivAt_id a).const_mul c)
    simpa [g, mul_div_cancel_right₀ _ hc] using hd.div_const c
  have hint : IntervalIntegrable (fun a ↦ Real.cos (c * a)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint]
  have hsin : Real.sin c = 0 := by
    have hmul : c = ((2 * m : ℕ) : ℝ) * Real.pi := by
      dsimp [c]; push_cast; ring
    rw [hmul, Real.sin_nat_mul_pi]
  simp [g, hsin]

private theorem not_ulln_without_compact_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let K : Set ℝ := Set.Ici (0 : ℝ)
    let F : ℝ → ℝ → ℝ := fun x a ↦ Real.cos (x * a)
    let M : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧ IsClosed K ∧ ¬ IsCompact K ∧
      Integrable M P ∧ (∀ a, ContinuousOn (fun x ↦ F x a) K) ∧
      (∀ x ∈ K, AEMeasurable (F x) P) ∧ (∀ x ∈ K, ∀ a, |F x a| ≤ M a) ∧
      ContinuousOn (fun x ↦ ∫ a, F x a ∂P) K ∧
      (∀ (y : ℕ → ℝ) (n : ℕ),
        (1 : ℝ) / 2 ≤ empiricalSupDiscrepancy P (F '' K) (fun k : Fin (n + 1) ↦ y k)) ∧
      ¬ IsGlivenkoCantelli P (F '' K) ∧ ¬ ∀ ε > 0, bracketingNumber P ε (F '' K) < ⊤ := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let K : Set ℝ := Set.Ici (0 : ℝ)
  let F : ℝ → ℝ → ℝ := fun x a ↦ Real.cos (x * a)
  let M : ℝ → ℝ := fun _ ↦ 1
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_volume_restrict_Icc
  have hK_not_cmp : ¬ IsCompact K := fun h ↦ by
    obtain ⟨B, hB⟩ := h.isBounded.subset_closedBall (0 : ℝ)
    have hmem : max 0 (B + 1) ∈ K := le_max_left 0 _
    have hball := Metric.mem_closedBall.mp (hB hmem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left 0 _)] at hball
    linarith [le_max_right 0 (B + 1)]
  have hM : Integrable M P := integrable_const 1
  have hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K := fun a ↦ by
    change ContinuousOn (fun x ↦ Real.cos (x * a)) K
    fun_prop
  have hmeas : ∀ x ∈ K, AEMeasurable (F x) P := fun x _ ↦
    (Continuous.measurable (by fun_prop : Continuous fun a ↦ Real.cos (x * a))).aemeasurable
  have hdom : ∀ x ∈ K, ∀ a, |F x a| ≤ M a := fun x _ a ↦ Real.abs_cos_le_one (x * a)
  -- Step 1: Lower-bound the uniform empirical discrepancy on every finite sample via Dirichlet
  -- pigeonhole alignment on the fractional parts of `(k * y i)`.
  have hdisc : ∀ (y : ℕ → ℝ) (n : ℕ),
      (1 : ℝ) / 2 ≤ empiricalSupDiscrepancy P (F '' K) (fun k : Fin (n + 1) ↦ y k) := by
    intro y n
    obtain ⟨m, hm, hcos⟩ := exists_nat_pos_cos_ge_half (fun k : Fin (n + 1) ↦ y k)
    let x₀ : ℝ := 2 * Real.pi * (m : ℝ)
    have hx₀K : x₀ ∈ K := Set.mem_Ici.mpr (by dsimp [x₀]; positivity)
    have hbdd : BddAbove ((fun f ↦
        |empiricalExpectation (fun k : Fin (n + 1) ↦ y k) f - ∫ a, f a ∂P|) '' (F '' K)) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h1 : |empiricalExpectation (fun k : Fin (n + 1) ↦ y k) (F x)| ≤ 1 := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · simpa using empiricalExpectation_mono (x := fun k : Fin (n + 1) ↦ y k)
            (f := fun _ ↦ (-1 : ℝ)) (g := F x) fun i ↦ (abs_le.mp (hdom x hx (y i))).1
        · simpa using empiricalExpectation_mono (x := fun k : Fin (n + 1) ↦ y k)
            (f := F x) (g := fun _ ↦ (1 : ℝ)) fun i ↦ (abs_le.mp (hdom x hx (y i))).2
      have h2 : |∫ a, F x a ∂P| ≤ 1 := by
        calc |∫ a, F x a ∂P|
          _ ≤ ∫ a, |F x a| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _, (1 : ℝ) ∂P := integral_mono_of_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
            (integrable_const 1) (ae_of_all P fun a ↦ hdom x hx a)
          _ = 1 := by simp
      linarith [abs_sub (empiricalExpectation (fun k : Fin (n + 1) ↦ y k) (F x)) (∫ a, F x a ∂P)]
    have hemp_ge : (1 : ℝ) / 2 ≤ empiricalExpectation (fun k : Fin (n + 1) ↦ y k) (F x₀) := by
      simpa using empiricalExpectation_mono (x := fun k : Fin (n + 1) ↦ y k)
        (f := fun _ ↦ (1 : ℝ) / 2) (g := F x₀) hcos
    have hint0 : ∫ a, F x₀ a ∂P = 0 := integral_Icc_zero_one_cos_two_pi_mul hm
    have hval : (1 : ℝ) / 2 ≤ |empiricalExpectation (fun k : Fin (n + 1) ↦ y k) (F x₀) -
        ∫ a, F x₀ a ∂P| := by
      rw [hint0, sub_zero, abs_of_nonneg (by linarith)]
      exact hemp_ge
    exact hval.trans (abs_sub_le_empiricalSupDiscrepancy hbdd ⟨x₀, hx₀K, rfl⟩)
  -- Step 2: Conclude failure of Glivenko–Cantelli convergence and finite bracketing numbers.
  have hnot_gc : ¬ IsGlivenkoCantelli P (F '' K) := by
    intro hgc
    obtain ⟨ω, hω⟩ := (isGlivenkoCantelli_iff.mp hgc).exists
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω) (1 / 4) (by norm_num)
    have h1 := hN N le_rfl
    have h2 := hdisc ω N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (empiricalSupDiscrepancy_nonneg _ _ _)] at h1
    linarith
  have hnot_br : ¬ ∀ ε > 0, bracketingNumber P ε (F '' K) < ⊤ := fun hbr ↦
    hnot_gc (isGlivenkoCantelli_of_bracketingNumber_lt_top P
      (by rintro _ ⟨x, hx, rfl⟩; exact hmeas x hx) hbr)
  exact ⟨hP, inferInstance, isClosed_Ici, hK_not_cmp, hM, hcont, hmeas, hdom,
    continuousOn_integral_of_dominated_compact hM (ae_of_all P hcont) hmeas
      (fun x hx ↦ ae_of_all P (hdom x hx)),
    hdisc, hnot_gc, hnot_br⟩

private lemma spike_integrable_and_integral_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun x a ↦
      if 0 < a ∧ a ≤ 1 then (1 / a ^ 2) * max 0 (1 - 2 * |x - a| / a ^ 2) else 0
    Integrable (F x) P ∧ ∫ a, F x a ∂P ≤ 9 := by
  intro P F
  have hF_meas : Measurable (F x) := by
    dsimp [F]
    refine Measurable.ite measurableSet_Ioc ?_ measurable_const
    exact (measurable_const.div (measurable_id.pow_const 2)).mul
      (measurable_const.max (measurable_const.sub
        ((measurable_const.mul (continuous_abs.measurable.comp
          (measurable_const.sub measurable_id))).div (measurable_id.pow_const 2))))
  have hF_nn : ∀ a, 0 ≤ F x a := fun a ↦ by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (by positivity) (le_max_left 0 _)
    · exact le_rfl
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · have hzero : F 0 = 0 := by
      ext a; dsimp [F]
      split_ifs with ha
      · have h1 : 2 * |0 - a| / a ^ 2 = 2 / a := by
          rw [zero_sub, abs_neg, abs_of_pos ha.1]
          field_simp
        have ha2 : 2 ≤ 2 / a := (le_div_iff₀ ha.1).mpr (by linarith [ha.2])
        have hle : 1 - 2 * |0 - a| / a ^ 2 ≤ 0 := by linarith
        rw [max_eq_left hle, mul_zero]
      · rfl
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · let J : Set ℝ := Set.Icc (x - 2 * x ^ 2) (x + 2 * x ^ 2)
    let G : ℝ → ℝ := J.indicator (fun _ ↦ 9 / (4 * x ^ 2))
    have hG_int_vol : Integrable G volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hG_int : Integrable G P := hG_int_vol.mono_measure Measure.restrict_le_self
    have hFG : ∀ a, F x a ≤ G a := fun a ↦ by
      dsimp [F, G]
      split_ifs with ha
      · by_cases hpos : 0 < 1 - 2 * |x - a| / a ^ 2
        · have hdiff : |x - a| < a ^ 2 / 2 := by
            have h1 : 2 * |x - a| / a ^ 2 < 1 := by linarith
            rw [div_lt_one (sq_pos_of_pos ha.1)] at h1
            linarith
          have ha_sq_le : a ^ 2 ≤ a := by nlinarith [ha.1, ha.2]
          have hhalf : |x - a| < a / 2 :=
            hdiff.trans_le (div_le_div_of_nonneg_right ha_sq_le zero_le_two)
          have hlow : 2 * x / 3 < a := by linarith [(abs_lt.mp hhalf).2]
          have hhi : a < 2 * x := by linarith [(abs_lt.mp hhalf).1]
          have ha_J : a ∈ J := by
            have hsq : a ^ 2 / 2 < 2 * x ^ 2 := by nlinarith [ha.1]
            have hxa : |x - a| < 2 * x ^ 2 := hdiff.trans hsq
            exact ⟨by linarith [(abs_lt.mp hxa).2], by linarith [(abs_lt.mp hxa).1]⟩
          rw [Set.indicator_of_mem ha_J]
          have hmax : max 0 (1 - 2 * |x - a| / a ^ 2) ≤ 1 :=
            max_le zero_le_one (sub_le_self 1 (by positivity))
          have hinv : 1 / a ^ 2 ≤ 9 / (4 * x ^ 2) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos ha.1) (by positivity)]
            nlinarith [ha.1, hx_pos]
          exact (mul_le_of_le_one_right (by positivity) hmax).trans hinv
        · rw [max_eq_left (not_lt.mp hpos), mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) a
      · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) a
    have hF_int : Integrable (F x) P := hG_int.mono' hF_meas.aestronglyMeasurable
      (ae_of_all P fun a ↦ by rw [Real.norm_of_nonneg (hF_nn a)]; exact hFG a)
    refine ⟨hF_int, ?_⟩
    have hle1 : ∫ a, F x a ∂P ≤ ∫ a, G a ∂P :=
      integral_mono hF_int hG_int hFG
    have hle2 : ∫ a, G a ∂P ≤ ∫ a, G a ∂volume :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all volume fun a ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) a) hG_int_vol
    have hval : ∫ a, G a ∂volume = 9 := by
      dsimp [G, J]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith [hx_pos]), smul_eq_mul]
      calc ((x + 2 * x ^ 2) - (x - 2 * x ^ 2)) * (9 / (4 * x ^ 2))
        _ = (4 * x ^ 2) * (9 / (4 * x ^ 2)) := by ring
        _ = 9 := mul_div_cancel₀ 9 (by positivity)
    exact hle1.trans (hle2.trans_eq hval)

private theorem not_ulln_without_dominated_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ := fun x a ↦
      if 0 < a ∧ a ≤ 1 then (1 / a ^ 2) * max 0 (1 - 2 * |x - a| / a ^ 2) else 0
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧ IsCompact K ∧ K.Nontrivial ∧
      (∀ a, ContinuousOn (fun x ↦ F x a) K) ∧ (∀ x ∈ K, Integrable (F x) P) ∧
      (¬ ∃ M : ℝ → ℝ, Integrable M P ∧ ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a) ∧
      ¬ IsGlivenkoCantelli P (F '' K) ∧ ¬ ∀ ε > 0, bracketingNumber P ε (F '' K) < ⊤ := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let F : ℝ → ℝ → ℝ := fun x a ↦
    if 0 < a ∧ a ≤ 1 then (1 / a ^ 2) * max 0 (1 - 2 * |x - a| / a ^ 2) else 0
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_volume_restrict_Icc
  have hK : IsCompact K := isCompact_Icc
  have hK_nt : K.Nontrivial := ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  -- Step 1: Verify parameter continuity and uniform `L¹(P)` integrability of the spike family.
  have hcont : ∀ a, ContinuousOn (fun x ↦ F x a) K := fun a ↦ by
    by_cases ha : 0 < a ∧ a ≤ 1
    · have heq : (fun x ↦ F x a) = fun x ↦ (1 / a ^ 2) * max 0 (1 - 2 * |x - a| / a ^ 2) := by
        ext x; simp [F, ha]
      rw [heq]
      exact Continuous.continuousOn (by fun_prop)
    · have heq : (fun x ↦ F x a) = fun _ ↦ 0 := by ext x; simp [F, ha]
      rw [heq]
      exact continuousOn_const
  have hint : ∀ x ∈ K, Integrable (F x) P := fun x hx ↦ (spike_integrable_and_integral_le x hx).1
  have hint_le : ∀ x ∈ K, ∫ a, F x a ∂P ≤ 9 := fun x hx ↦ (spike_integrable_and_integral_le x hx).2
  have hF_nn : ∀ x a, 0 ≤ F x a := fun x a ↦ by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (by positivity) (le_max_left 0 _)
    · exact le_rfl
  -- Step 2: Apply the second Borel–Cantelli lemma to `E_ev k = {0 < ω k ≤ 1 / (4 (k + 1))}`.
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
  let E_ev : ℕ → Set (ℕ → ℝ) := fun k ↦
    {ω | 0 < ω k ∧ ω k ≤ 1 / (4 * ((k : ℝ) + 1))}
  have hE_meas : ∀ k, MeasurableSet (E_ev k) := fun k ↦
    (measurable_pi_apply k) measurableSet_Ioc
  have hE_indep : iIndepSet E_ev μ :=
    (iIndepSet_iff_meas_biInter hE_meas).2 fun S ↦
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P)).meas_biInter
        fun k _ ↦ ⟨Set.Ioc 0 (1 / (4 * ((k : ℝ) + 1))), measurableSet_Ioc, rfl⟩
  have hE_prob : ∀ k : ℕ, μ (E_ev k) = ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) := fun k ↦ by
    have hmap : μ.map (fun ω : ℕ → ℝ ↦ ω k) = P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) k).map_eq
    have hpre : E_ev k = (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Set.Ioc 0 (1 / (4 * ((k : ℝ) + 1))) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Ioc, hmap]
    have hsub : Set.Ioc 0 (1 / (4 * ((k : ℝ) + 1))) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
      mem_Icc_zero_one_of_le_one_div_four_mul hz.1.le hz.2
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub, Real.volume_Ioc,
      sub_zero]
  have hE_sum : (∑' k : ℕ, μ (E_ev k)) = ∞ := by
    simp_rw [hE_prob]
    by_contra hne
    have hsum_toReal : Summable (fun k : ℕ ↦ (ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1)))).toReal) :=
      ENNReal.summable_toReal hne
    have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 1))) :=
      hsum_toReal.congr fun k ↦ ENNReal.toReal_ofReal (by positivity)
    have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
      simpa [mul_inv, mul_left_comm, mul_comm] using hsum.mul_left 4
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using hharm))
  have hae_lim : ∀ᵐ ω ∂μ, ω ∈ limsup E_ev atTop :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hE_meas)).mpr
      (measure_limsup_eq_one hE_meas hE_indep hE_sum))
  -- Step 3: Evaluate at `x = ω k` on `E_ev k` to force discrepancy `≥ 7` infinitely often,
  -- refuting Glivenko–Cantelli, integrable domination, and finite bracketing.
  have hnot_gc : ¬ IsGlivenkoCantelli P (F '' K) := by
    intro hgc
    obtain ⟨ω, hω_lim, hω_gc⟩ := (hae_lim.and (isGlivenkoCantelli_iff.mp hgc)).exists
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω_gc) 1 one_pos
    obtain ⟨k, hkN, hkE⟩ := (mem_limsup_iff_frequently_mem.mp hω_lim).forall_exists_of_atTop N
    have hωk_K : ω k ∈ K := mem_Icc_zero_one_of_le_one_div_four_mul hkE.1.le hkE.2
    have hbdd : BddAbove ((fun f ↦
        |empiricalExpectation (fun i : Fin (k + 1) ↦ ω i) f - ∫ a, f a ∂P|) '' (F '' K)) := by
      choose C hC using fun i : Fin (k + 1) ↦
        (hK.image_of_continuousOn (hcont (ω i)).abs).bddAbove
      refine ⟨((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), C i + 9, ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h1 : |empiricalExpectation (fun i : Fin (k + 1) ↦ ω i) (F x)| ≤
          ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), C i := by
        rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        exact Finset.sum_le_sum fun i _ ↦ hC i ⟨x, hx, rfl⟩
      have h2 : |∫ a, F x a ∂P| ≤ 9 := by
        rw [abs_of_nonneg (integral_nonneg (fun a ↦ hF_nn x a))]
        exact hint_le x hx
      linarith [abs_sub (empiricalExpectation (fun i : Fin (k + 1) ↦ ω i) (F x)) (∫ a, F x a ∂P)]
    have hF_peak : F (ω k) (ω k) = 1 / (ω k) ^ 2 := by
      have ha : 0 < ω k ∧ ω k ≤ 1 := ⟨hkE.1, hωk_K.2⟩
      simp [F, ha]
    have hemp_ge : 16 ≤ empiricalExpectation (fun i : Fin (k + 1) ↦ ω i) (F (ω k)) := by
      rw [empiricalExpectation_def, Fintype.card_fin]
      let i₀ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      have hsum_ge : F (ω k) (ω i₀) ≤ ∑ i : Fin (k + 1), F (ω k) (ω i) :=
        Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ F (ω k) (ω i))
          (fun i _ ↦ hF_nn (ω k) (ω i)) (Finset.mem_univ i₀)
      have hωk_pos : 0 < ω k := hkE.1
      have hωk_le : ω k ≤ 1 / (4 * ((k : ℝ) + 1)) := hkE.2
      have hterm : 16 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * (1 / (ω k) ^ 2) := by
        have hsq : (ω k) ^ 2 ≤ 1 / (16 * ((k : ℝ) + 1) ^ 2) :=
          (pow_le_pow_left₀ hωk_pos.le hωk_le 2).trans_eq (by field_simp; ring)
        rw [← one_div, one_div_mul_one_div, le_div_iff₀ (by positivity)]
        push_cast
        have h1 : 16 * ((k : ℝ) + 1) * (ω k) ^ 2 ≤ 16 * ((k : ℝ) + 1) ^ 2 * (ω k) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (sq_nonneg _)
        have h2 : 16 * ((k : ℝ) + 1) ^ 2 * (ω k) ^ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp)
        linarith
      calc (16 : ℝ)
        _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * (1 / (ω k) ^ 2) := hterm
        _ = ((k + 1 : ℕ) : ℝ)⁻¹ * F (ω k) (ω i₀) := by
          have hi₀ : (i₀ : ℕ) = k := rfl
          rw [hi₀, hF_peak]
        _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1), F (ω k) (ω i) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hint_k : ∫ a, F (ω k) a ∂P ≤ 9 := hint_le (ω k) hωk_K
    have hval : 7 ≤ |empiricalExpectation (fun i : Fin (k + 1) ↦ ω i) (F (ω k)) -
        ∫ a, F (ω k) a ∂P| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hdisc : 7 ≤ empiricalSupDiscrepancy P (F '' K) (fun i : Fin (k + 1) ↦ ω i) :=
      hval.trans (abs_sub_le_empiricalSupDiscrepancy hbdd ⟨ω k, hωk_K, rfl⟩)
    have hlt1 := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (empiricalSupDiscrepancy_nonneg _ _ _)] at hlt1
    linarith
  have hnot_dom : ¬ ∃ M : ℝ → ℝ, Integrable M P ∧ ∀ x ∈ K, ∀ᵐ a ∂P, |F x a| ≤ M a := by
    rintro ⟨M, hM, hdom⟩
    exact hnot_gc (isGlivenkoCantelli_of_compact_continuous_dominated P hK hM hcont
      (fun x hx ↦ (hint x hx).aemeasurable) hdom)
  have hnot_br : ¬ ∀ ε > 0, bracketingNumber P ε (F '' K) < ⊤ := fun hbr ↦
    hnot_gc (isGlivenkoCantelli_of_bracketingNumber_lt_top P
      (by rintro _ ⟨x, hx, rfl⟩; exact (hint x hx).aemeasurable) hbr)
  exact ⟨hP, inferInstance, hK, hK_nt, hcont, hint, hnot_dom, hnot_gc, hnot_br⟩

end Witnesses

end PaperLib.ProbabilityTheory
