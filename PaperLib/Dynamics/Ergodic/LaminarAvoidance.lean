/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak-Limit Group Invariance and Probabilistic Avoidance of Exceptional Sets

This module develops weak-convergence, nested closed-support, probabilistic avoidance, and
ergodic-disintegration equidistribution tools for invariant probability measures and convex
mixtures on Borel spaces admitting outer continuous approximations of closed sets
(`HasOuterApproxClosed`). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Weak-limit group invariance and nested closed support**:
   bounded-continuous integral characterization of `SMulInvariantMeasure`, preservation of group
   invariance under weak limits and shrinking closed-set supports `⋂ k, K k`, and invariance of
   weak limits of pushforwards along a continuous map equivariant on `⋂ k, K k` (including
   subsequential Prokhorov extraction on compact metrizable spaces).
2. **Probabilistic avoidance of countable closed null families**:
   Markov selection for finite convex combinations and extraction of a weakly convergent
   subsequence of strictly positive-weight components avoiding any countable family of closed
   null sets on a compact metrizable Borel space.
3. **Ergodic-decomposition equidistribution**:
   disintegration of closed-set measures via outer continuous approximations and equidistribution
   to a reference probability measure under an ergodic dichotomy or convex decomposition with a
   null exceptional family.
4. **Non-vacuity and sharpness checks**:
   concrete `[Nontrivial]` positive and counterexample checks on `Bool` under the canonical
   `Equiv.Perm Bool` action.

## Main definitions

None.

## Main results

* `Dynamics.smulInvariantMeasure_iff_forall_integral_smul_eq`: bounded-continuous observable
  criterion for `G`-invariance of finite Borel measures.
* `Dynamics.weakLimit_integral_smul_eq`, `Dynamics.weakLimit_smulInvariant`: preservation of
  observable-integral invariance and `SMulInvariantMeasure` under weak limits.
* `Dynamics.weakLimit_support_iInter`: concentration of weak limits on `⋂ k, K k` for shrinking
  closed supports.
* `Dynamics.smulInvariantMeasure_map_of_equivariantOn`,
  `Dynamics.exists_weakLimit_subseq_of_compactSpace`,
  `Dynamics.weakLimit_map_smulInvariant_of_equivariantOn_iInter`,
  `Dynamics.weakLimit_map_smulInvariant_of_compactSpace`: equivariant pushforward invariance and
  compact metrizable nested-closed weak-limit pushforward invariance.
* `Dynamics.exists_mem_of_convex_sum_lt`, `Dynamics.exists_selected_avoiding_closed_null_family`:
  finite convex-combination Markov selection and probabilistic avoidance of countable closed null
  families.
* `Dynamics.integral_measureReal_closed_of_disintegration`,
  `Dynamics.eq_reference_of_ergodic_dichotomy_and_null_exceptional`,
  `Dynamics.eq_reference_of_convex_decomposition_and_null_exceptional`: closed-set disintegration
  and ergodic-dichotomy / convex-mixture equidistribution.
* `Dynamics.exists_nontrivial_weakLimit_map_smulInvariant`,
  `Dynamics.exists_nontrivial_non_smulInvariant_of_not_equivariant`,
  `Dynamics.exists_nontrivial_avoiding_closed_null_family`,
  `Dynamics.exists_nontrivial_ergodic_dichotomy_witness`: concrete non-vacuity and sharpness
  checks on `Bool`.

## References

* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete **62**, Springer, Cham, 2016, `doi:10.1007/978-3-319-47721-3`.
* M. Einsiedler and T. Ward, *Ergodic Theory: with a view towards Number Theory*, Graduate Texts
  in Mathematics **259**, Springer-Verlag, London, 2011, `doi:10.1007/978-0-85729-021-2`,
  ISBN 978-0-85729-020-5.
* G. Greschonig and K. Schmidt, *Ergodic decomposition of quasi-invariant probability measures*,
  Colloquium Mathematicum **84/85** (2000), 495–514, `doi:10.4064/cm-84/85-2-495-514`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland, 2021, `doi:10.1007/978-3-030-61871-1`,
  ISBN 978-3-030-61871-1.

## Tags

ergodic theory, weak convergence, group invariance, Prokhorov theorem, ergodic decomposition,
exceptional sets
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Dynamics

/-! ### Weak-limit group invariance on nested closed spaces -/

section WeakLimitInvariance

/-- On a Borel space with outer continuous approximations of closed sets, a finite Borel measure
is invariant under a continuous scalar action `G` if and only if every bounded continuous real
function has `G`-invariant integral. -/
theorem smulInvariantMeasure_iff_forall_integral_smul_eq
    {G Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] [SMul G Y] [ContinuousConstSMul G Y]
    (μ : Measure Y) [IsFiniteMeasure μ] :
    SMulInvariantMeasure G Y μ ↔
      ∀ (g : G) (f : Y →ᵇ ℝ), ∫ y, f (g • y) ∂μ = ∫ y, f y ∂μ := by
  constructor
  · intro hinv g f
    have hmeas : Measurable (fun y : Y ↦ g • y) := (continuous_const_smul g).measurable
    have hmap : μ.map (fun y : Y ↦ g • y) = μ := by
      ext s hs
      rw [Measure.map_apply hmeas hs, hinv.measure_preimage_smul g hs]
    rw [← integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable, hmap]
  · intro hint
    refine ⟨fun g s hs ↦ ?_⟩
    have hmeas : Measurable (fun y : Y ↦ g • y) := (continuous_const_smul g).measurable
    have : IsFiniteMeasure (μ.map (fun y : Y ↦ g • y)) := Measure.isFiniteMeasure_map μ _
    have hmap : μ.map (fun y : Y ↦ g • y) = μ := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
      exact hint g f
    rw [← Measure.map_apply hmeas hs, hmap]

/-- If probability measures `μs i` converge weakly along a `NeBot` filter `L` to `μ` and
eventually preserve integrals of bounded continuous observables under a continuous action of `G`,
then `μ` also preserves integrals of all bounded continuous observables under `G`. -/
theorem weakLimit_integral_smul_eq
    {ι G Y : Type*} {L : Filter ι} [L.NeBot]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SMul G Y] [ContinuousConstSMul G Y]
    {μs : ι → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (hlim : Tendsto μs L (𝓝 μ))
    (hinv : ∀ᶠ i in L, ∀ (g : G) (f : Y →ᵇ ℝ),
      ∫ y, f (g • y) ∂(μs i : Measure Y) = ∫ y, f y ∂(μs i : Measure Y))
    (g : G) (f : Y →ᵇ ℝ) :
    ∫ y, f (g • y) ∂(μ : Measure Y) = ∫ y, f y ∂(μ : Measure Y) := by
  let fg : Y →ᵇ ℝ := f.compContinuous ⟨fun y ↦ g • y, continuous_const_smul g⟩
  have h1 : Tendsto (fun i ↦ ∫ y, f (g • y) ∂(μs i : Measure Y)) L
      (𝓝 (∫ y, f (g • y) ∂(μ : Measure Y))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fg
  have h2 : Tendsto (fun i ↦ ∫ y, f y ∂(μs i : Measure Y)) L
      (𝓝 (∫ y, f y ∂(μ : Measure Y))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have heq : (fun i ↦ ∫ y, f (g • y) ∂(μs i : Measure Y)) =ᶠ[L]
      (fun i ↦ ∫ y, f y ∂(μs i : Measure Y)) :=
    hinv.mono fun i hi ↦ hi g f
  exact tendsto_nhds_unique h1 (h2.congr' heq.symm)

/-- Weak limits of `G`-invariant Borel probability measures on a space with outer continuous
approximations of closed sets are `G`-invariant. -/
theorem weakLimit_smulInvariant
    {ι G Y : Type*} {L : Filter ι} [L.NeBot]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    [SMul G Y] [ContinuousConstSMul G Y]
    {μs : ι → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (hlim : Tendsto μs L (𝓝 μ))
    (hinv : ∀ᶠ i in L, SMulInvariantMeasure G Y (μs i : Measure Y)) :
    SMulInvariantMeasure G Y (μ : Measure Y) := by
  rw [smulInvariantMeasure_iff_forall_integral_smul_eq]
  refine weakLimit_integral_smul_eq hlim ?_
  exact hinv.mono fun i hi ↦
    (smulInvariantMeasure_iff_forall_integral_smul_eq (μs i : Measure Y)).mp hi

/-- If probability measures `μs k` converge weakly to `μ` on a space with outer continuous
approximations of closed sets, and each `μs k` is supported on `K k` for an antitone sequence of
closed sets `K`, then `μ` is supported on `⋂ k, K k`. -/
theorem weakLimit_support_iInter
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {K : ℕ → Set Y} (hK_anti : Antitone K) (hK_closed : ∀ k, IsClosed (K k))
    {μs : ℕ → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hsupp : ∀ k, (μs k : Measure Y) (K k)ᶜ = 0) :
    (μ : Measure Y) (⋂ k, K k)ᶜ = 0 := by
  rw [Set.compl_iInter]
  refine measure_iUnion_null fun n ↦ ?_
  have hev : ∀ᶠ k in atTop, (μs k : Measure Y) (K n) = 1 := by
    refine eventually_atTop.mpr ⟨n, fun k hnk ↦ ?_⟩
    have hnull : (μs k : Measure Y) (K n)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (hK_anti hnk)) (hsupp k)
    exact (prob_compl_eq_zero_iff (hK_closed n).measurableSet).mp hnull
  have hlimsup : atTop.limsup (fun k ↦ (μs k : Measure Y) (K n)) = 1 := by
    rw [Filter.limsup_congr hev, limsup_const]
  have hle : 1 ≤ (μ : Measure Y) (K n) := by
    simpa only [hlimsup] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (hK_closed n)
  exact (prob_compl_eq_zero_iff (hK_closed n).measurableSet).mpr (le_antisymm prob_le_one hle)

/-- Pushing forward a `G`-invariant measure `μ` supported on a set `S` by a measurable map
`Ω : Y → X` that is `G`-equivariant on `S` produces a `G`-invariant measure on `X`. -/
theorem smulInvariantMeasure_map_of_equivariantOn
    {G Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [SMul G Y] [SMul G X] [MeasurableConstSMul G X]
    {μ : Measure Y} [SMulInvariantMeasure G Y μ]
    {S : Set Y} (hsupp : μ Sᶜ = 0)
    {Ω : Y → X} (hΩ : Measurable Ω)
    (heq : ∀ g : G, ∀ y ∈ S, Ω (g • y) = g • Ω y) :
    SMulInvariantMeasure G X (μ.map Ω) := by
  refine ⟨fun g A hA ↦ ?_⟩
  have hpre : MeasurableSet ((fun x : X ↦ g • x) ⁻¹' A) :=
    hA.preimage (measurable_const_smul g)
  rw [Measure.map_apply hΩ hpre, Measure.map_apply hΩ hA]
  have hS_ae : ∀ᵐ y ∂μ, y ∈ S := mem_ae_iff.mpr hsupp
  have hae : (Ω ⁻¹' ((fun x : X ↦ g • x) ⁻¹' A) : Set Y) =ᵐ[μ]
      ((fun y : Y ↦ g • y) ⁻¹' (Ω ⁻¹' A)) :=
    hS_ae.mono fun y hy ↦ by simp only [Set.mem_preimage, heq g y hy]
  rw [measure_congr hae, SMulInvariantMeasure.measure_preimage_smul g (hA.preimage hΩ)]

/-- On a compact metrizable Borel space, every sequence of Borel probability measures admits a
weakly convergent subsequence. -/
theorem exists_weakLimit_subseq_of_compactSpace
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μs : ℕ → ProbabilityMeasure Y) :
    ∃ (μ : ProbabilityMeasure Y) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  let _ : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := μs) (fun _ ↦ Set.mem_univ _)
  exact ⟨μ, φ, hφ, hlim⟩

/-- **Nested-closed weak-limit pushforward invariance**: if `G`-invariant probability measures
`μs k` supported on decreasing closed sets `K k` converge weakly to `μ` on `Y`, and their
pushforwards along a continuous map `Ω : Y → X` that is `G`-equivariant on `⋂ k, K k` converge
weakly to `ν` on `X`, then `ν` is `G`-invariant. -/
theorem weakLimit_map_smulInvariant_of_equivariantOn_iInter
    {G Y X : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [SMul G Y] [ContinuousConstSMul G Y] [SMul G X] [ContinuousConstSMul G X]
    {K : ℕ → Set Y} (hK_anti : Antitone K) (hK_closed : ∀ k, IsClosed (K k))
    {Ω : Y → X} (hΩ : Continuous Ω)
    (heq : ∀ g : G, ∀ y ∈ ⋂ k, K k, Ω (g • y) = g • Ω y)
    {μs : ℕ → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y} {ν : ProbabilityMeasure X}
    (hinv : ∀ k, SMulInvariantMeasure G Y (μs k : Measure Y))
    (hsupp : ∀ k, (μs k : Measure Y) (K k)ᶜ = 0)
    (hlimY : Tendsto μs atTop (𝓝 μ))
    (hlimX : Tendsto (fun k ↦ (μs k).map Ω) atTop (𝓝 ν)) :
    SMulInvariantMeasure G X (ν : Measure X) := by
  have : SMulInvariantMeasure G Y (μ : Measure Y) :=
    weakLimit_smulInvariant hlimY (Eventually.of_forall hinv)
  have hμ_supp : (μ : Measure Y) (⋂ k, K k)ᶜ = 0 :=
    weakLimit_support_iInter hK_anti hK_closed hlimY hsupp
  have hmap_lim : Tendsto (fun k ↦ (μs k).map Ω) atTop (𝓝 (μ.map Ω)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hlimY hΩ
  have hν_eq : ν = μ.map Ω := tendsto_nhds_unique hlimX hmap_lim
  rw [hν_eq, ProbabilityMeasure.toMeasure_map]
  exact smulInvariantMeasure_map_of_equivariantOn hμ_supp hΩ.measurable heq

/-- **Sequential compactness extraction for nested-compact pushforward invariance**: if `Y` is a
compact metrizable Borel space, `μs k` are `G`-invariant probability measures supported on
decreasing closed sets `K k`, and `Ω : Y → X` is continuous and `G`-equivariant on `⋂ k, K k`,
then any weak limit `ν` of `(μs k).map Ω` is `G`-invariant (without assuming `μs` itself
converges). -/
theorem weakLimit_map_smulInvariant_of_compactSpace
    {G Y X : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [SMul G Y] [ContinuousConstSMul G Y] [SMul G X] [ContinuousConstSMul G X]
    {K : ℕ → Set Y} (hK_anti : Antitone K) (hK_closed : ∀ k, IsClosed (K k))
    {Ω : Y → X} (hΩ : Continuous Ω)
    (heq : ∀ g : G, ∀ y ∈ ⋂ k, K k, Ω (g • y) = g • Ω y)
    {μs : ℕ → ProbabilityMeasure Y} {ν : ProbabilityMeasure X}
    (hinv : ∀ k, SMulInvariantMeasure G Y (μs k : Measure Y))
    (hsupp : ∀ k, (μs k : Measure Y) (K k)ᶜ = 0)
    (hlimX : Tendsto (fun k ↦ (μs k).map Ω) atTop (𝓝 ν)) :
    SMulInvariantMeasure G X (ν : Measure X) := by
  obtain ⟨μ, φ, hφ, hlimY⟩ := exists_weakLimit_subseq_of_compactSpace μs
  have hsupp' : ∀ k, ((μs ∘ φ) k : Measure Y) (K k)ᶜ = 0 := fun k ↦
    measure_mono_null (Set.compl_subset_compl.mpr (hK_anti (hφ.id_le k))) (hsupp (φ k))
  have hlimX' : Tendsto (fun k ↦ ((μs ∘ φ) k).map Ω) atTop (𝓝 ν) :=
    hlimX.comp hφ.tendsto_atTop
  exact weakLimit_map_smulInvariant_of_equivariantOn_iInter hK_anti hK_closed hΩ heq
    (fun k ↦ hinv (φ k)) hsupp' hlimY hlimX'

end WeakLimitInvariance

/-! ### Probabilistic avoidance of countable closed null families -/

section ProbabilisticAvoidance

/-- **Finite convex-combination Markov selection**: if a convex combination
`∑ i ∈ s, a i * x i` is strictly less than `r`, then some index `i ∈ s` with strictly positive
weight `0 < a i` satisfies `x i < r`. -/
theorem exists_mem_of_convex_sum_lt {ι : Type*} {s : Finset ι} {a x : ι → ℝ} {r : ℝ}
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) (ha_sum : ∑ i ∈ s, a i = 1)
    (hsum_lt : ∑ i ∈ s, a i * x i < r) :
    ∃ i ∈ s, 0 < a i ∧ x i < r := by
  by_contra hno
  push Not at hno
  have hterm : ∀ i ∈ s, a i * r ≤ a i * x i := fun i hi ↦ by
    rcases (ha_nonneg i hi).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hno i hi hpos) hpos.le
  have hsum_ge : r ≤ ∑ i ∈ s, a i * x i := by
    calc r = (∑ i ∈ s, a i) * r := by rw [ha_sum, one_mul]
      _ = ∑ i ∈ s, a i * r := Finset.sum_mul s a r
      _ ≤ ∑ i ∈ s, a i * x i := Finset.sum_le_sum hterm
  linarith

private lemma sum_half_pow_add_two_lt (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (k + 2) < 1 / 2 := by
  have heq : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [heq j]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) := by positivity
  linarith

/-- Lift an `ℝ≥0`-valued bounded continuous function to an `ℝ`-valued bounded continuous function
preserving pointwise values. -/
private def bcfNNRealToReal {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) : X →ᵇ ℝ :=
  BoundedContinuousFunction.comp NNReal.toReal NNReal.isometry_coe.lipschitzWith f

private lemma bcfNNRealToReal_apply {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) (x : X) :
    bcfNNRealToReal f x = (f x : ℝ) := rfl

private lemma tendsto_integral_apprSeq_real
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {F : Set X} (hF : IsClosed F) (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun r ↦ ∫ x, bcfNNRealToReal (hF.apprSeq r) x ∂μ) atTop (𝓝 (μ.real F)) := by
  have hlin := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ
  have hreal : Tendsto (fun r ↦ (∫⁻ x, (hF.apprSeq r x : ℝ≥0∞) ∂μ).toReal) atTop
      (𝓝 ((μ F).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ F)).comp hlin
  exact hreal.congr fun r ↦
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral (hF.apprSeq r) μ

private lemma measure_eq_zero_of_measureReal_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} (hs : μ.real s = 0) : μ s = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ s)).mp hs

private lemma exists_bcf_outerApprox_lt
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {μ₀ : Measure X} [IsFiniteMeasure μ₀]
    {K : Set X} (hK_closed : IsClosed K) (hK_null : μ₀ K = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X →ᵇ ℝ, (∀ x, 0 ≤ h x) ∧ (∀ x ∈ K, h x = 1) ∧ ∫ x, h x ∂μ₀ < ε := by
  have hlim := tendsto_integral_apprSeq_real hK_closed μ₀
  have hreal_zero : μ₀.real K = 0 := by rw [Measure.real_def, hK_null, ENNReal.toReal_zero]
  rw [hreal_zero] at hlim
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨bcfNNRealToReal (hK_closed.apprSeq r), fun _ ↦ NNReal.coe_nonneg _, fun x hx ↦ ?_, hr⟩
  rw [bcfNNRealToReal_apply, HasOuterApproxClosed.apprSeq_apply_eq_one hK_closed r hx,
    NNReal.coe_one]

/-- **Probabilistic selection avoiding a countable family of closed null sets**:
let `X` be a compact metrizable Borel space, `ν₀` a Borel probability measure on `X`, and
`T : ℕ → Set X` a countable family of closed sets with `ν₀ (T n) = 0` for all `n`.
Suppose for each `m : ℕ` we have finite weights `a m i ≥ 0` summing to `1` over `i ∈ I m` and
probability measures `νs m i` whose convex combinations converge weakly to `ν₀`. Then there exist
a strictly increasing sequence `m : ℕ → ℕ`, selected indices `sel j ∈ I (m j)` with strictly
positive weight `0 < a (m j) (sel j)`, and a Borel probability measure `ν` on `X` such that
`νs (m j) (sel j) → ν` weakly and `ν (T n) = 0` for every `n` (hence `ν (⋃ n, T n) = 0`). -/
theorem exists_selected_avoiding_closed_null_family
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {ι : ℕ → Type*} (I : ∀ m, Finset (ι m)) (a : ∀ m, ι m → ℝ)
    (νs : ∀ m, ι m → ProbabilityMeasure X) (ν₀ : ProbabilityMeasure X)
    {T : ℕ → Set X} (hT_closed : ∀ n, IsClosed (T n))
    (hT_null : ∀ n, (ν₀ : Measure X) (T n) = 0)
    (ha_nonneg : ∀ m, ∀ i ∈ I m, 0 ≤ a m i)
    (ha_sum : ∀ m, ∑ i ∈ I m, a m i = 1)
    (hweak : ∀ f : X →ᵇ ℝ,
      Tendsto (fun m ↦ ∑ i ∈ I m, a m i * ∫ x, f x ∂(νs m i : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(ν₀ : Measure X)))) :
    ∃ (m : ℕ → ℕ) (sel : ∀ j, ι (m j)) (ν : ProbabilityMeasure X),
      StrictMono m ∧
      (∀ j, sel j ∈ I (m j)) ∧
      (∀ j, 0 < a (m j) (sel j)) ∧
      Tendsto (fun j ↦ νs (m j) (sel j)) atTop (𝓝 ν) ∧
      (∀ n, (ν : Measure X) (T n) = 0) ∧
      (ν : Measure X) (⋃ n, T n) = 0 := by
  -- Step 1: Choose nonnegative bounded continuous test functions `h k ≥ 1_{K_k}` on finite unions
  -- `K k = ⋃ n ≤ k, T n` with `∫ h k dν₀ < 2^{-(k+2)} / (k + 1)`.
  let K : ℕ → Set X := fun k ↦ ⋃ n ∈ Finset.range (k + 1), T n
  have hK_closed : ∀ k, IsClosed (K k) := fun k ↦
    (Finset.finite_toSet (Finset.range (k + 1))).isClosed_biUnion fun n _ ↦ hT_closed n
  have hK_null : ∀ k, (ν₀ : Measure X) (K k) = 0 := fun k ↦
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun n _ ↦ hT_null n
  have hchoose : ∀ k : ℕ, ∃ h : X →ᵇ ℝ, (∀ x, 0 ≤ h x) ∧ (∀ x ∈ K k, h x = 1) ∧
      ∫ x, h x ∂(ν₀ : Measure X) < 1 / ((2 : ℝ) ^ (k + 2) * (k + 1 : ℝ)) := fun k ↦
    exists_bcf_outerApprox_lt (hK_closed k) (hK_null k) (by positivity)
  choose h hh_nonneg hh_one hh_int using hchoose
  -- Step 2: Combine `h 0, …, h j` into `W j = ∑ k ≤ j, (k + 1) h k` with `∫ W j dν₀ < 1`.
  let W : ℕ → (X →ᵇ ℝ) := fun j ↦ ∑ k ∈ Finset.range (j + 1), ((k + 1 : ℝ) • h k)
  have hW_int : ∀ (j : ℕ) (μ : ProbabilityMeasure X),
      ∫ x, W j x ∂(μ : Measure X) =
        ∑ k ∈ Finset.range (j + 1), (k + 1 : ℝ) * ∫ x, h k x ∂(μ : Measure X) := by
    intro j μ
    have hfun : (fun x ↦ W j x) =
        fun x ↦ ∑ k ∈ Finset.range (j + 1), ((k + 1 : ℝ) * h k x) := by
      ext x
      simp [W, smul_eq_mul]
    rw [hfun, integral_finsetSum _ fun k _ ↦
        (BoundedContinuousFunction.integrable (μ : Measure X) (h k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hW_lt_one : ∀ j : ℕ, ∫ x, W j x ∂(ν₀ : Measure X) < 1 := by
    intro j
    rw [hW_int j ν₀]
    have hlt_sum : ∑ k ∈ Finset.range (j + 1), (k + 1 : ℝ) * ∫ x, h k x ∂(ν₀ : Measure X) <
        ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (k + 2) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩ fun k _ ↦ ?_
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      calc (k + 1 : ℝ) * ∫ x, h k x ∂(ν₀ : Measure X)
          < (k + 1 : ℝ) * (1 / ((2 : ℝ) ^ (k + 2) * (k + 1 : ℝ))) :=
            mul_lt_mul_of_pos_left (hh_int k) hk_pos
        _ = (1 / 2 : ℝ) ^ (k + 2) := by
            rw [one_div_pow]
            field_simp [hk_pos.ne']
    linarith [sum_half_pow_add_two_lt j]
  -- Step 3: Select strictly increasing `m₀ j` and positive-weight `sel₀ j` with `∫ W j < 1`.
  choose M hM using fun j : ℕ ↦
    eventually_atTop.mp ((hweak (W j)).eventually (gt_mem_nhds (hW_lt_one j)))
  let m₀ : ℕ → ℕ := Nat.rec (M 0) (fun j prev ↦ max (prev + 1) (M (j + 1)))
  have hm₀_strict : StrictMono m₀ :=
    strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (Nat.lt_succ_self (m₀ j)) (le_max_left _ _)
  have hm₀_ge : ∀ j, M j ≤ m₀ j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hsel_exists : ∀ j : ℕ, ∃ i ∈ I (m₀ j),
      0 < a (m₀ j) i ∧ ∫ x, W j x ∂(νs (m₀ j) i : Measure X) < 1 := fun j ↦
    exists_mem_of_convex_sum_lt (ha_nonneg (m₀ j)) (ha_sum (m₀ j)) (hM j (m₀ j) (hm₀_ge j))
  choose sel₀ hsel₀_mem hsel₀_pos hsel₀_lt using hsel_exists
  have hsel₀_hk : ∀ j k, k ≤ j →
      ∫ x, h k x ∂(νs (m₀ j) (sel₀ j) : Measure X) ≤ 1 / (k + 1 : ℝ) := by
    intro j k hkj
    have hterm_nonneg : ∀ l ∈ Finset.range (j + 1),
        0 ≤ (l + 1 : ℝ) * ∫ x, h l x ∂(νs (m₀ j) (sel₀ j) : Measure X) := fun l _ ↦
      mul_nonneg (by positivity) (integral_nonneg (hh_nonneg l))
    have hle_sum : (k + 1 : ℝ) * ∫ x, h k x ∂(νs (m₀ j) (sel₀ j) : Measure X) ≤
        ∑ l ∈ Finset.range (j + 1), (l + 1 : ℝ) * ∫ x, h l x ∂(νs (m₀ j) (sel₀ j) : Measure X) :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))
    rw [← hW_int j (νs (m₀ j) (sel₀ j))] at hle_sum
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < k + 1)).mpr (hle_sum.trans (hsel₀_lt j).le)
  -- Step 4: Extract a weakly convergent subsequence `ν` and prove `ν (T n) = 0` for all `n`.
  obtain ⟨ν, φ, hφ_strict, hν_lim⟩ :=
    exists_weakLimit_subseq_of_compactSpace (fun j ↦ νs (m₀ j) (sel₀ j))
  have hT_zero : ∀ n, (ν : Measure X) (T n) = 0 := by
    intro n
    have hreal_le : ∀ k ≥ n, (ν : Measure X).real (T n) ≤ 1 / (k + 1 : ℝ) := by
      intro k hnk
      have hind_le : (ν : Measure X).real (T n) ≤ ∫ x, h k x ∂(ν : Measure X) := by
        rw [← integral_indicator_one (hT_closed n).measurableSet]
        refine integral_mono
          ((integrable_indicator_iff (hT_closed n).measurableSet).mpr
            (integrable_const _).integrableOn)
          (BoundedContinuousFunction.integrable (ν : Measure X) (h k)) fun x ↦ ?_
        by_cases hx : x ∈ T n
        · rw [Set.indicator_of_mem hx,
            hh_one k x (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)) hx)]
          exact le_rfl
        · rw [Set.indicator_of_notMem hx]
          exact hh_nonneg k x
      have hlim_hk : Tendsto (fun ℓ ↦ ∫ x, h k x ∂(νs (m₀ (φ ℓ)) (sel₀ (φ ℓ)) : Measure X))
          atTop (𝓝 (∫ x, h k x ∂(ν : Measure X))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim (h k)
      have hint_le : ∫ x, h k x ∂(ν : Measure X) ≤ 1 / (k + 1 : ℝ) :=
        le_of_tendsto hlim_hk
          (eventually_atTop.mpr ⟨k, fun ℓ hkl ↦ hsel₀_hk (φ ℓ) k (hkl.trans (hφ_strict.id_le ℓ))⟩)
      exact hind_le.trans hint_le
    have hreal_nonpos : (ν : Measure X).real (T n) ≤ 0 :=
      ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (eventually_atTop.mpr ⟨n, hreal_le⟩)
    exact measure_eq_zero_of_measureReal_eq_zero (le_antisymm hreal_nonpos measureReal_nonneg)
  exact ⟨m₀ ∘ φ, fun ℓ ↦ sel₀ (φ ℓ), ν, hm₀_strict.comp hφ_strict,
    fun ℓ ↦ hsel₀_mem (φ ℓ), fun ℓ ↦ hsel₀_pos (φ ℓ), hν_lim, hT_zero,
    measure_iUnion_null hT_zero⟩

end ProbabilisticAvoidance

/-! ### Ergodic-decomposition equidistribution -/

section ErgodicDichotomy

/-- If a probability measure `ν` on a space with outer continuous approximations of closed sets
disintegrates on bounded continuous observables as
`∫ x, f x ∂ν = ∫ b, (∫ x, f x ∂(η b)) ∂ρ`, then for every closed set `F`, the component
evaluation `b ↦ (η b).real F` is `ρ`-integrable and integrates to `ν.real F`. -/
theorem integral_measureReal_closed_of_disintegration
    {X B : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace B] {ρ : Measure B} [IsFiniteMeasure ρ]
    {ν : ProbabilityMeasure X} {η : B → ProbabilityMeasure X}
    (hmeas : ∀ f : X →ᵇ ℝ, AEStronglyMeasurable (fun b ↦ ∫ x, f x ∂(η b : Measure X)) ρ)
    (hdisint : ∀ f : X →ᵇ ℝ,
      ∫ x, f x ∂(ν : Measure X) = ∫ b, (∫ x, f x ∂(η b : Measure X)) ∂ρ)
    {F : Set X} (hF : IsClosed F) :
    Integrable (fun b ↦ (η b : Measure X).real F) ρ ∧
      ∫ b, (η b : Measure X).real F ∂ρ = (ν : Measure X).real F := by
  let g : ℕ → B → ℝ := fun r b ↦ ∫ x, bcfNNRealToReal (hF.apprSeq r) x ∂(η b : Measure X)
  have hg_meas : ∀ r, AEStronglyMeasurable (g r) ρ := fun r ↦
    hmeas (bcfNNRealToReal (hF.apprSeq r))
  have hg_bound : ∀ r, ∀ᵐ b ∂ρ, ‖g r b‖ ≤ (1 : ℝ) := fun r ↦ Eventually.of_forall fun b ↦ by
    have hnonneg : 0 ≤ g r b := integral_nonneg fun _ ↦ NNReal.coe_nonneg _
    have hle : g r b ≤ 1 := by
      calc g r b ≤ ∫ _x, (1 : ℝ) ∂(η b : Measure X) := by
            refine integral_mono (BoundedContinuousFunction.integrable (η b : Measure X) _)
              (integrable_const (1 : ℝ)) fun x ↦ ?_
            exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF r x
        _ = 1 := by simp
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have hg_lim : ∀ᵐ b ∂ρ, Tendsto (fun r ↦ g r b) atTop (𝓝 ((η b : Measure X).real F)) :=
    Eventually.of_forall fun b ↦ tendsto_integral_apprSeq_real hF (η b : Measure X)
  have hlim_meas : AEStronglyMeasurable (fun b ↦ (η b : Measure X).real F) ρ :=
    aestronglyMeasurable_of_tendsto_ae atTop hg_meas hg_lim
  have hlim_int : Integrable (fun b ↦ (η b : Measure X).real F) ρ :=
    Integrable.of_bound hlim_meas 1 <| Eventually.of_forall fun b ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hdom : Tendsto (fun r ↦ ∫ b, g r b ∂ρ) atTop
      (𝓝 (∫ b, (η b : Measure X).real F ∂ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas (integrable_const 1)
      hg_bound hg_lim
  have hν_lim : Tendsto (fun r ↦ ∫ b, g r b ∂ρ) atTop (𝓝 ((ν : Measure X).real F)) := by
    simpa only [g, ← hdisint] using tendsto_integral_apprSeq_real hF (ν : Measure X)
  exact ⟨hlim_int, tendsto_nhds_unique hdom hν_lim⟩

/-- **Ergodic-decomposition equidistribution theorem**: suppose `ν` and `ν₀` are Borel
probability measures on a space `X` with outer continuous approximations of closed sets,
`T : ℕ → Set X` is a countable family of closed `ν`-null sets, and `ν` admits a disintegration
`∫ f dν = ∫ (∫ f dη_b) dρ(b)` over a probability space `(B, ρ)` such that `ρ`-almost every
component `η b` is either `ν₀` or assigns full mass `1` to some `T n`. Then `η b = ν₀` for
`ρ`-almost every `b` and `ν = ν₀`. -/
theorem eq_reference_of_ergodic_dichotomy_and_null_exceptional
    {X B : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {ν ν₀ : ProbabilityMeasure X} {η : B → ProbabilityMeasure X}
    {T : ℕ → Set X} (hT_closed : ∀ n, IsClosed (T n))
    (hT_null : ∀ n, (ν : Measure X) (T n) = 0)
    (hmeas : ∀ f : X →ᵇ ℝ, AEStronglyMeasurable (fun b ↦ ∫ x, f x ∂(η b : Measure X)) ρ)
    (hdisint : ∀ f : X →ᵇ ℝ,
      ∫ x, f x ∂(ν : Measure X) = ∫ b, (∫ x, f x ∂(η b : Measure X)) ∂ρ)
    (hdich : ∀ᵐ b ∂ρ, η b = ν₀ ∨ ∃ n, (η b : Measure X) (T n) = 1) :
    (∀ᵐ b ∂ρ, η b = ν₀) ∧ ν = ν₀ := by
  have hae_null_each : ∀ n : ℕ, ∀ᵐ b ∂ρ, (η b : Measure X) (T n) = 0 := by
    intro n
    obtain ⟨hint, hint_eq⟩ :=
      integral_measureReal_closed_of_disintegration hmeas hdisint (hT_closed n)
    have hzero : ∫ b, (η b : Measure X).real (T n) ∂ρ = 0 := by
      rw [hint_eq, Measure.real_def, hT_null n, ENNReal.toReal_zero]
    have hae_real : (fun b ↦ (η b : Measure X).real (T n)) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ measureReal_nonneg) hint).mp hzero
    exact hae_real.mono fun _ hb ↦ measure_eq_zero_of_measureReal_eq_zero hb
  have hae_eq : ∀ᵐ b ∂ρ, η b = ν₀ := by
    filter_upwards [hdich, ae_all_iff.mpr hae_null_each] with b hb hnull
    rcases hb with hν₀ | ⟨n, hn⟩
    · exact hν₀
    · exfalso
      rw [hnull n] at hn
      exact zero_ne_one hn
  refine ⟨hae_eq, ProbabilityMeasure.toMeasure_injective ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [hdisint f]
  have hcongr : (fun b ↦ ∫ x, f x ∂(η b : Measure X)) =ᵐ[ρ]
      fun _ ↦ ∫ x, f x ∂(ν₀ : Measure X) :=
    hae_eq.mono fun _ hb ↦ by dsimp only; rw [hb]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- **Two-component convex-decomposition equidistribution**: if a Borel probability measure `ν`
decomposes as `ν = θ ν₀ + (1 - θ) μ_exc` (`0 ≤ θ ≤ 1`) on bounded continuous observables, where
`μ_exc` is supported on a countable union `⋃ n, T n` of measurable `ν`-null sets, then `θ = 1`
and `ν = ν₀`. -/
theorem eq_reference_of_convex_decomposition_and_null_exceptional
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {ν ν₀ μ_exc : ProbabilityMeasure X} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {T : ℕ → Set X} (hT_null : ∀ n, (ν : Measure X) (T n) = 0)
    (hsupp : (μ_exc : Measure X) (⋃ n, T n) = 1)
    (hdecomp : ∀ f : X →ᵇ ℝ,
      ∫ x, f x ∂(ν : Measure X) =
        θ * ∫ x, f x ∂(ν₀ : Measure X) + (1 - θ) * ∫ x, f x ∂(μ_exc : Measure X)) :
    θ = 1 ∧ ν = ν₀ := by
  let μ_mix : Measure X :=
    ENNReal.ofReal θ • (ν₀ : Measure X) + ENNReal.ofReal (1 - θ) • (μ_exc : Measure X)
  have : IsFiniteMeasure μ_mix := by
    refine ⟨?_⟩
    simp only [μ_mix, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hν_eq_mix : (ν : Measure X) = μ_mix := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [hdecomp f]
    have h1 : Integrable (f : X → ℝ) (ENNReal.ofReal θ • (ν₀ : Measure X)) :=
      (BoundedContinuousFunction.integrable (ν₀ : Measure X) f).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (f : X → ℝ) (ENNReal.ofReal (1 - θ) • (μ_exc : Measure X)) :=
      (BoundedContinuousFunction.integrable (μ_exc : Measure X) f).smul_measure
        ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hθ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ₁),
      smul_eq_mul, smul_eq_mul]
  have hunion_null : (ν : Measure X) (⋃ n, T n) = 0 := measure_iUnion_null hT_null
  have h1mθ_zero : ENNReal.ofReal (1 - θ) = 0 := by
    have hcalc : ENNReal.ofReal θ * (ν₀ : Measure X) (⋃ n, T n) +
        ENNReal.ofReal (1 - θ) = 0 := by
      have h := congr_arg (fun m : Measure X ↦ m (⋃ n, T n)) hν_eq_mix
      simpa only [hunion_null, μ_mix, add_apply, smul_apply, smul_eq_mul,
        hsupp, mul_one] using h.symm
    exact (add_eq_zero.mp hcalc).2
  have hθ_eq : θ = 1 := by
    have hle : 1 - θ ≤ 0 := ENNReal.ofReal_eq_zero.mp h1mθ_zero
    linarith
  refine ⟨hθ_eq, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [hν_eq_mix]
  simp only [μ_mix, hθ_eq, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_smul,
    zero_smul, add_zero]

end ErgodicDichotomy

/-! ### Concrete `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def boolUniformProb : ProbabilityMeasure Bool :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.count, by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma smulInvariant_boolUniformProb :
    SMulInvariantMeasure (Equiv.Perm Bool) Bool (boolUniformProb : Measure Bool) := by
  refine ⟨fun g s hs ↦ ?_⟩
  have hpre : MeasurableSet ((fun x : Bool ↦ g • x) ⁻¹' s) := measurable_of_finite _ hs
  simp only [boolUniformProb, ProbabilityMeasure.coe_mk, smul_apply, smul_eq_mul,
    Measure.count_apply hpre, Measure.count_apply hs]
  congr 2
  exact Set.encard_preimage_of_bijective g.bijective s

private lemma boolUniformProb_false :
    (boolUniformProb : Measure Bool) {false} = (2 : ℝ≥0∞)⁻¹ := by
  simp [boolUniformProb]

private lemma boolDiracTrue_false_eq_zero :
    ((Measure.dirac true).toProbabilityMeasure : Measure Bool) {false} = 0 := by
  simp

private lemma boolPermSwap_preimage_true :
    (fun x : Bool ↦ Equiv.swap true false • x) ⁻¹' ({true} : Set Bool) = {false} := by
  ext b
  cases b <;> simp [Equiv.Perm.smul_def]

/-- Concrete `[Nontrivial]` positive witness for `weakLimit_map_smulInvariant_of_compactSpace`:
on the nontrivial compact metric space `Bool` with the canonical `Equiv.Perm Bool` action, the
uniform probability measure pushed forward by the identity satisfies all hypotheses and yields an
invariant limit. -/
theorem exists_nontrivial_weakLimit_map_smulInvariant :
    ∃ (μs : ℕ → ProbabilityMeasure Bool) (ν : ProbabilityMeasure Bool),
      (∀ k, SMulInvariantMeasure (Equiv.Perm Bool) Bool (μs k : Measure Bool)) ∧
      Tendsto (fun k ↦ (μs k).map id) atTop (𝓝 ν) ∧
      SMulInvariantMeasure (Equiv.Perm Bool) Bool (ν : Measure Bool) := by
  have : ContinuousConstSMul (Equiv.Perm Bool) Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hmap : Tendsto (fun _ : ℕ ↦ boolUniformProb.map id) atTop (𝓝 boolUniformProb) := by
    have h : (fun _ : ℕ ↦ boolUniformProb.map id) = fun _ ↦ boolUniformProb := by
      ext _ s _
      simp [ProbabilityMeasure.map]
    rw [h]
    exact tendsto_const_nhds
  refine ⟨fun _ ↦ boolUniformProb, boolUniformProb, fun _ ↦ smulInvariant_boolUniformProb, hmap, ?_⟩
  exact weakLimit_map_smulInvariant_of_compactSpace (G := Equiv.Perm Bool)
    (K := fun _ ↦ Set.univ) antitone_const (fun _ ↦ isClosed_univ) continuous_id
    (fun _ _ _ ↦ rfl) (fun _ ↦ smulInvariant_boolUniformProb)
    (fun _ ↦ by rw [Set.compl_univ, measure_empty]) hmap

/-- Sharpness counterexample for `weakLimit_map_smulInvariant_of_compactSpace`: dropping
equivariance of `Ω` on `⋂ k, K k` destroys `G`-invariance of the weak limit, even when every `μs k`
is `G`-invariant on the compact metric space `Bool`. -/
theorem exists_nontrivial_non_smulInvariant_of_not_equivariant :
    ∃ (Ω : Bool → Bool) (μs : ℕ → ProbabilityMeasure Bool) (ν : ProbabilityMeasure Bool),
      Continuous Ω ∧
      (∀ k, SMulInvariantMeasure (Equiv.Perm Bool) Bool (μs k : Measure Bool)) ∧
      Tendsto (fun k ↦ (μs k).map Ω) atTop (𝓝 ν) ∧
      ¬ SMulInvariantMeasure (Equiv.Perm Bool) Bool (ν : Measure Bool) := by
  let Ω : Bool → Bool := fun _ ↦ true
  let ν : ProbabilityMeasure Bool := (Measure.dirac true).toProbabilityMeasure
  have hmap_eq : boolUniformProb.map Ω = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]
    rfl
  refine ⟨Ω, fun _ ↦ boolUniformProb, ν, continuous_const, fun _ ↦ smulInvariant_boolUniformProb,
    ?_, ?_⟩
  · simp only [hmap_eq]
    exact tendsto_const_nhds
  · intro hinv
    have hpre := hinv.measure_preimage_smul (Equiv.swap true false) (measurableSet_singleton true)
    rw [boolPermSwap_preimage_true] at hpre
    simp [ν] at hpre

/-- Concrete `[Nontrivial]` witness for `exists_selected_avoiding_closed_null_family` on `Bool`:
convex mixtures `(1 - 1/(m+2)) δ_true + (1/(m+2)) δ_false` converging to `δ_true` avoid the
closed null family `T n = {false}` via selection of `δ_true`. -/
theorem exists_nontrivial_avoiding_closed_null_family :
    ∃ (ν₀ : ProbabilityMeasure Bool) (T : ℕ → Set Bool),
      (∀ n, IsClosed (T n)) ∧
      (∀ n, (ν₀ : Measure Bool) (T n) = 0) ∧
      (∃ (m : ℕ → ℕ) (sel : ℕ → Bool) (ν : ProbabilityMeasure Bool),
        StrictMono m ∧
        Tendsto (fun j ↦ (Measure.dirac (sel j)).toProbabilityMeasure) atTop (𝓝 ν) ∧
        (∀ n, (ν : Measure Bool) (T n) = 0) ∧
        (ν : Measure Bool) (⋃ n, T n) = 0) := by
  let ν₀ : ProbabilityMeasure Bool := (Measure.dirac true).toProbabilityMeasure
  let T : ℕ → Set Bool := fun _ ↦ {false}
  let a : ℕ → Bool → ℝ := fun m b ↦
    if b then 1 - 1 / (m + 2 : ℝ) else 1 / (m + 2 : ℝ)
  let νs : ℕ → Bool → ProbabilityMeasure Bool := fun _ b ↦ (Measure.dirac b).toProbabilityMeasure
  have hT_closed : ∀ n, IsClosed (T n) := fun _ ↦ isClosed_singleton
  have hT_null : ∀ n, (ν₀ : Measure Bool) (T n) = 0 := fun _ ↦ boolDiracTrue_false_eq_zero
  have ha_nonneg : ∀ m, ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ a m b := fun m b _ ↦ by
    cases b
    · simp only [a, Bool.false_eq_true, ↓reduceIte]
      positivity
    · simp only [a, ↓reduceIte, sub_nonneg]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
  have ha_sum : ∀ m, ∑ b ∈ (Finset.univ : Finset Bool), a m b = 1 := fun m ↦ by simp [a]
  have hweak : ∀ f : Bool →ᵇ ℝ,
      Tendsto (fun m ↦ ∑ b ∈ (Finset.univ : Finset Bool),
        a m b * ∫ x, f x ∂(νs m b : Measure Bool)) atTop
        (𝓝 (∫ x, f x ∂(ν₀ : Measure Bool))) := by
    intro f
    have hsimp : (fun m ↦ ∑ b ∈ (Finset.univ : Finset Bool),
        a m b * ∫ x, f x ∂(νs m b : Measure Bool)) =
        fun m ↦ f true + (1 / ((m + 1 : ℕ) + 1 : ℝ)) * (f false - f true) := by
      ext m
      rw [Fintype.sum_bool]
      simp only [a, νs, Measure.coe_toProbabilityMeasure, integral_dirac, ↓reduceIte,
        Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsimp, show ∫ x, f x ∂(ν₀ : Measure Bool) = f true from integral_dirac _ _]
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (h0.mul_const (f false - f true))
  obtain ⟨m, sel, ν, hm, _, _, hlim, hnull, hunion⟩ :=
    exists_selected_avoiding_closed_null_family (fun _ ↦ Finset.univ) a νs ν₀
      hT_closed hT_null ha_nonneg ha_sum hweak
  exact ⟨ν₀, T, hT_closed, hT_null, m, sel, ν, hm, hlim, hnull, hunion⟩

/-- Concrete `[Nontrivial]` positive and sharpness witness for
`eq_reference_of_ergodic_dichotomy_and_null_exceptional` on `Bool`: when `ν (T n) = 0` holds,
the theorem yields `(∀ᵐ b ∂ρ, η b = δ_true) ∧ ν = δ_true`, whereas dropping `ν (T n) = 0` allows
`boolUniformProb ≠ δ_true` with the same dichotomy on components. -/
theorem exists_nontrivial_ergodic_dichotomy_witness :
    ∃ (ν₀ ν_bad : ProbabilityMeasure Bool) (T : ℕ → Set Bool),
      (∀ n, IsClosed (T n)) ∧
      (∀ n, (ν₀ : Measure Bool) (T n) = 0) ∧
      ν_bad ≠ ν₀ ∧
      (∃ (ρ_good : Measure Bool) (η : Bool → ProbabilityMeasure Bool),
        IsProbabilityMeasure ρ_good ∧
        (∀ᵐ b ∂ρ_good, η b = ν₀) ∧
        (∀ f : Bool →ᵇ ℝ,
          ∫ x, f x ∂(ν₀ : Measure Bool) =
            ∫ b, (∫ x, f x ∂(η b : Measure Bool)) ∂ρ_good)) ∧
      (∃ (ρ_bad : Measure Bool) (η : Bool → ProbabilityMeasure Bool),
        IsProbabilityMeasure ρ_bad ∧
        (∀ f : Bool →ᵇ ℝ,
          ∫ x, f x ∂(ν_bad : Measure Bool) =
            ∫ b, (∫ x, f x ∂(η b : Measure Bool)) ∂ρ_bad) ∧
        (∀ᵐ b ∂ρ_bad, η b = ν₀ ∨ ∃ n, (η b : Measure Bool) (T n) = 1)) := by
  let ν₀ : ProbabilityMeasure Bool := (Measure.dirac true).toProbabilityMeasure
  let T : ℕ → Set Bool := fun _ ↦ {false}
  let η : Bool → ProbabilityMeasure Bool := fun b ↦ (Measure.dirac b).toProbabilityMeasure
  have hT_closed : ∀ n, IsClosed (T n) := fun _ ↦ isClosed_singleton
  have hT_null : ∀ n, (ν₀ : Measure Bool) (T n) = 0 := fun _ ↦ boolDiracTrue_false_eq_zero
  have hne : boolUniformProb ≠ ν₀ := by
    intro heq
    have hval := congr_arg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool) {false}) heq
    rw [boolUniformProb_false, boolDiracTrue_false_eq_zero] at hval
    exact ENNReal.inv_ne_zero.mpr (by norm_num) hval
  have hη_int : ∀ (f : Bool →ᵇ ℝ), (fun b ↦ ∫ x, f x ∂(η b : Measure Bool)) = fun b ↦ f b :=
    fun f ↦ by ext b; exact integral_dirac _ _
  have hdisint_good : ∀ f : Bool →ᵇ ℝ,
      ∫ x, f x ∂(ν₀ : Measure Bool) =
        ∫ b, (∫ x, f x ∂(η b : Measure Bool)) ∂(ν₀ : Measure Bool) := fun f ↦ by
    rw [hη_int f]
  have hdich : ∀ (ρ : Measure Bool),
      ∀ᵐ b ∂ρ, η b = ν₀ ∨ ∃ n, (η b : Measure Bool) (T n) = 1 := fun ρ ↦
    Eventually.of_forall fun b ↦ by
      cases b
      · exact Or.inr ⟨0, by simp [η, T]⟩
      · exact Or.inl rfl
  have hgood := eq_reference_of_ergodic_dichotomy_and_null_exceptional
    (ρ := (ν₀ : Measure Bool)) (ν := ν₀) (ν₀ := ν₀) (η := η) (T := T)
    hT_closed hT_null
    (fun f ↦ by rw [hη_int f]; exact (measurable_of_finite _).aestronglyMeasurable)
    hdisint_good (hdich _)
  exact ⟨ν₀, boolUniformProb, T, hT_closed, hT_null, hne,
    ⟨(ν₀ : Measure Bool), η, inferInstance, hgood.1, hdisint_good⟩,
    ⟨(boolUniformProb : Measure Bool), η, inferInstance, fun f ↦ by rw [hη_int f], hdich _⟩⟩

end Witnesses

end Dynamics
