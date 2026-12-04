/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.PseudoMinorization
public import PaperLib.Probability.MarkovChain.HarrisErgodic

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Multi-Step Doeblin–Harris SLLN Lift and Uniform Ergodicity Equivalence

This module develops two general-state-space Markov chain ergodicity frameworks:

1. **Multi-step Doeblin–Harris SLLN lift**: if `κ ^ n₀` (`1 ≤ n₀`) satisfies global Doeblin
   minorization `IsDoeblinMinorized (κ ^ n₀) ε ν` with `0 < ε` and `π` is a `κ`-invariant
   probability measure, then `tvDist ((κ ^ n) x) π ≤ 2 * (1 - ε) ^ (n / n₀) → 0`, `κ` is
   globally `π`-Harris recurrent (`Kernel.IsHarrisRecurrent`), and `0`- and `1`-indexed Cesàro
   averages of any `f ∈ L¹(π)` converge `markovChainLaw μ κ`-almost surely to `∫ x, f x ∂π` for
   every initial probability measure `μ`.
2. **Hernández-Lerma–Montes-de-Oca–Cavazos-Cadena (1991, Theorem 3.2) uniform ergodicity
   conditions (a)–(i)** for a family of Markov kernels `K : ι → Kernel E E`:
   uniform point minorization (`IsUniformPointMinorized`, (a)), uniform power minorization
   (`IsUniformPowerMinorized`, (b)), uniform bounded-below density
   (`IsUniformBoundedBelowDensity`, (c)), uniform minorized density (`IsUniformMinorizedDensity`,
   (d)), uniform power majorization below mass `2` (`IsUniformPowerMajorized`, (e)), uniform power
   Dobrushin contraction `< 1` (`IsUniformPowerDobrushinLtOne`, (f)), uniform policy-dependent power
   minorization (`IsUniformPolicyPowerMinorized`, (g)), uniform geometric ergodicity
   (`IsUniformGeomErgodic`, (h)), and uniform total-variation ergodicity (`IsUniformErgodic`, (i)),
   together with all implication bridges, the four-way `List.TFAE` equivalence of `(f)–(i)`, and
   concrete positive and separation witnesses on `Bool`.

## Main declarations

* `ProbabilityTheory.IsDoeblinMinorized.tvDist_pow_comp_invariant_le_of_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.tvDist_pow_invariant_le_of_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.tendsto_tvDist_pow_comp_of_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.tendsto_tvDist_pow_of_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.isHarrisRecurrent_of_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.ae_tendsto_cesaro_of_pow`,
  `ProbabilityTheory.IsDoeblinMinorized.ae_tendsto_cesaro_succ_of_pow`.
* `ProbabilityTheory.IsUniformPointMinorized`, `ProbabilityTheory.IsUniformPowerMinorized`,
  `ProbabilityTheory.isUniformPowerMinorized_iff_doeblin`,
  `ProbabilityTheory.IsUniformBoundedBelowDensity`, `ProbabilityTheory.IsUniformMinorizedDensity`,
  `ProbabilityTheory.IsUniformPowerMajorized`, `ProbabilityTheory.IsUniformPowerDobrushinLtOne`,
  `ProbabilityTheory.isUniformPowerDobrushinLtOne_iff_dobrushinCoeff`,
  `ProbabilityTheory.IsUniformPolicyPowerMinorized`, `ProbabilityTheory.IsUniformGeomErgodic`,
  `ProbabilityTheory.IsUniformErgodic`, `ProbabilityTheory.isUniformErgodic_iff_tendsto_iSup`.
* `ProbabilityTheory.IsUniformPointMinorized.to_isUniformPowerMinorized`,
  `ProbabilityTheory.IsUniformPowerMajorized.to_isUniformPowerDobrushinLtOne`,
  `ProbabilityTheory.IsUniformBoundedBelowDensity.to_isUniformMinorizedDensity`,
  `ProbabilityTheory.IsUniformMinorizedDensity.to_isUniformPowerMinorized`,
  `ProbabilityTheory.IsUniformPowerMinorized.to_isUniformPolicyPowerMinorized`,
  `ProbabilityTheory.IsUniformPowerMinorized.to_isUniformPowerDobrushinLtOne`,
  `ProbabilityTheory.IsUniformPowerDobrushinLtOne.to_isUniformGeomErgodic`,
  `ProbabilityTheory.IsUniformGeomErgodic.to_isUniformErgodic`,
  `ProbabilityTheory.IsUniformErgodic.to_isUniformPolicyPowerMinorized`,
  `ProbabilityTheory.IsUniformPolicyPowerMinorized.to_isUniformPowerDobrushinLtOne`,
  `ProbabilityTheory.tfae_uniformErgodicity`.
* `ProbabilityTheory.isUniformPointMinorized_resetMixtureKernel`,
  `ProbabilityTheory.isUniformPowerDobrushinLtOne_const_dirac_bool`,
  `ProbabilityTheory.isUniformPolicyPowerMinorized_const_dirac_bool`,
  `ProbabilityTheory.isUniformGeomErgodic_const_dirac_bool`,
  `ProbabilityTheory.isUniformErgodic_const_dirac_bool`,
  `ProbabilityTheory.not_isUniformPowerMinorized_const_dirac_bool`,
  `ProbabilityTheory.not_isUniformPointMinorized_const_dirac_bool`,
  `ProbabilityTheory.not_isUniformPowerMajorized_const_dirac_bool`,
  `ProbabilityTheory.isUniformPointMinorized_resetMixture_bool`,
  `ProbabilityTheory.isUniformPowerMinorized_resetMixture_bool`,
  `ProbabilityTheory.isUniformBoundedBelowDensity_resetMixture_bool`,
  `ProbabilityTheory.isUniformMinorizedDensity_resetMixture_bool`,
  `ProbabilityTheory.isUniformPowerMajorized_resetMixture_bool`,
  `ProbabilityTheory.isUniformPowerDobrushinLtOne_resetMixture_bool`,
  `ProbabilityTheory.isUniformPolicyPowerMinorized_resetMixture_bool`,
  `ProbabilityTheory.isUniformGeomErgodic_resetMixture_bool`,
  `ProbabilityTheory.isUniformErgodic_resetMixture_bool`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Multi-Step Doeblin–Harris SLLN Lift -/

section MultiStepDoeblinHarris

variable {E : Type*} [MeasurableSpace E]

/-- **Multi-step Doeblin geometric mixing toward an invariant probability measure (`μ`-averaged)**:
under `IsDoeblinMinorized (κ ^ n₀) ε ν` and `κ.Invariant π`,
`tvDist ((κ ^ n) ∘ₘ μ) π ≤ 2 * (1 - ε) ^ (n / n₀)`. -/
theorem IsDoeblinMinorized.tvDist_pow_comp_invariant_le_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) {μ π : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) ∘ₘ μ) π ≤ 2 * (1 - ε) ^ (n / n₀) := by
  linarith [h.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := μ) hπ n]

/-- **Multi-step Doeblin geometric mixing toward an invariant probability measure (pointwise)**:
under `IsDoeblinMinorized (κ ^ n₀) ε ν` and `κ.Invariant π`,
`tvDist ((κ ^ n) x) π ≤ 2 * (1 - ε) ^ (n / n₀)`. -/
theorem IsDoeblinMinorized.tvDist_pow_invariant_le_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) {π : Measure E}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) (x : E) :
    tvDist ((κ ^ n) x) π ≤ 2 * (1 - ε) ^ (n / n₀) := by
  have hcomp := h.tvDist_pow_comp_invariant_le_of_pow (μ := Measure.dirac x) hπ n
  rwa [Measure.dirac_bind (κ ^ n).measurable x] at hcomp

private lemma tendsto_pow_div_atTop_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) : Tendsto (fun n : ℕ ↦ r ^ (n / n₀)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b * n₀, fun _ hn ↦ (Nat.le_div_iff_mul_le hn₀).mpr hn⟩)

/-- **Multi-step Doeblin total-variation convergence (`μ`-averaged)**: if `κ ^ n₀` (`1 ≤ n₀`)
satisfies global Doeblin minorization with `0 < ε` and `π` is a `κ`-invariant probability measure,
then `tvDist ((κ ^ n) ∘ₘ μ) π → 0` for every initial probability measure `μ`. -/
theorem IsDoeblinMinorized.tendsto_tvDist_pow_comp_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 1 ≤ n₀)
    (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel E E) ∘ₘ μ) π) atTop (𝓝 0) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure π
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 - ε) ^ (n / n₀)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_div_atTop_zero (sub_nonneg.mpr h.eps_le_one) (sub_lt_self 1 hε) hn₀).const_mul 2
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (h.tvDist_pow_comp_invariant_le_of_pow hπ) hlim

/-- **Multi-step Doeblin total-variation convergence (pointwise)**: if `κ ^ n₀` (`1 ≤ n₀`)
satisfies global Doeblin minorization with `0 < ε` and `π` is a `κ`-invariant probability measure,
then `tvDist ((κ ^ n) x) π → 0` for every initial state `x : E`. -/
theorem IsDoeblinMinorized.tendsto_tvDist_pow_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 1 ≤ n₀)
    (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x : E) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0) := by
  have hcomp := h.tendsto_tvDist_pow_comp_of_pow hn₀ hε hπ (Measure.dirac x)
  simpa only [Measure.dirac_bind (κ ^ _).measurable x] using hcomp

/-- **Multi-step Doeblin–Harris recurrence lift**: if `κ ^ n₀` (`1 ≤ n₀`) satisfies global Doeblin
minorization with `0 < ε` and `π` is a `κ`-invariant probability measure, then `κ` is globally
`π`-Harris recurrent. -/
theorem IsDoeblinMinorized.isHarrisRecurrent_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 1 ≤ n₀)
    (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.IsHarrisRecurrent π :=
  Kernel.isHarrisRecurrent_of_tendsto_tvDist hπ (h.tendsto_tvDist_pow_of_pow hn₀ hε hπ)

/-- **Multi-step Doeblin–Harris Birkhoff SLLN (`0`-indexed)**: under `n₀`-step global Doeblin
minorization (`1 ≤ n₀`, `0 < ε`) with `κ`-invariant probability measure `π`, `0`-indexed Cesàro
averages of any `f ∈ L¹(π)` converge `markovChainLaw μ κ`-almost surely to `∫ x, f x ∂π` for
every initial probability measure `μ`. -/
theorem IsDoeblinMinorized.ae_tendsto_cesaro_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 1 ≤ n₀)
    (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : E → ℝ}
    (hf : Integrable f π) (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω n))
        atTop (𝓝 (∫ x, f x ∂π)) :=
  (h.isHarrisRecurrent_of_pow hn₀ hε hπ).ae_tendsto_cesaro hπ hf μ

/-- **Multi-step Doeblin–Harris Birkhoff SLLN (`1`-indexed)**: under `n₀`-step global Doeblin
minorization (`1 ≤ n₀`, `0 < ε`) with `κ`-invariant probability measure `π`, `1`-indexed Cesàro
averages of any `f ∈ L¹(π)` converge `markovChainLaw μ κ`-almost surely to `∫ x, f x ∂π` for
every initial probability measure `μ`. -/
theorem IsDoeblinMinorized.ae_tendsto_cesaro_succ_of_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν : Measure E} (h : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 1 ≤ n₀)
    (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : E → ℝ}
    (hf : Integrable f π) (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂markovChainLaw μ κ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (ω (n + 1)))
        atTop (𝓝 (∫ x, f x ∂π)) :=
  (h.isHarrisRecurrent_of_pow hn₀ hε hπ).ae_tendsto_cesaro_succ hπ hf μ

end MultiStepDoeblinHarris

/-! ### 2. Uniform Ergodicity Conditions (a)–(i) -/

section UniformErgodicityDefs

variable {ι E : Type*} [MeasurableSpace E]

/-- **Condition (a) — Uniform point minorization**: there exist a target state `x* : E` and
`β > 0` such that `ENNReal.ofReal β ≤ K i x {x*}` for every parameter `i` and state `x`. -/
def IsUniformPointMinorized (K : ι → Kernel E E) : Prop :=
  ∃ x₀ : E, ∃ β : ℝ, 0 < β ∧ ∀ i x, ENNReal.ofReal β ≤ K i x {x₀}

/-- Definitional unfolding of `IsUniformPointMinorized`. -/
theorem isUniformPointMinorized_def (K : ι → Kernel E E) :
    IsUniformPointMinorized K =
      (∃ x₀ : E, ∃ β : ℝ, 0 < β ∧ ∀ i x, ENNReal.ofReal β ≤ K i x {x₀}) := by rfl

/-- Characterization of `IsUniformPointMinorized`. -/
@[simp, grind =]
theorem isUniformPointMinorized_iff {K : ι → Kernel E E} :
    IsUniformPointMinorized K ↔
      ∃ x₀ : E, ∃ β : ℝ, 0 < β ∧ ∀ i x, ENNReal.ofReal β ≤ K i x {x₀} := by rfl

/-- **Condition (b) — Uniform power minorization**: there exist `1 ≤ t` and a nonzero finite
measure `μ` on `E` such that `μ B ≤ (K i ^ t) x B` for every `i`, `x`, and measurable `B`. -/
def IsUniformPowerMinorized (K : ι → Kernel E E) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ ∃ μ : Measure E, 0 < μ univ ∧ IsFiniteMeasure μ ∧
    ∀ i x (B : Set E), MeasurableSet B → μ B ≤ (K i ^ t) x B

/-- Definitional unfolding of `IsUniformPowerMinorized`. -/
theorem isUniformPowerMinorized_def (K : ι → Kernel E E) :
    IsUniformPowerMinorized K =
      (∃ t : ℕ, 1 ≤ t ∧ ∃ μ : Measure E, 0 < μ univ ∧ IsFiniteMeasure μ ∧
        ∀ i x (B : Set E), MeasurableSet B → μ B ≤ (K i ^ t) x B) := by rfl

/-- Characterization of `IsUniformPowerMinorized`. -/
@[simp, grind =]
theorem isUniformPowerMinorized_iff {K : ι → Kernel E E} :
    IsUniformPowerMinorized K ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ μ : Measure E, 0 < μ univ ∧ IsFiniteMeasure μ ∧
        ∀ i x (B : Set E), MeasurableSet B → μ B ≤ (K i ^ t) x B := by rfl

/-- Equivalence between `IsUniformPowerMinorized K` and global `t`-step Doeblin minorization with a
common probability measure `ν` and uniform positive weight `β > 0`. -/
theorem isUniformPowerMinorized_iff_doeblin {K : ι → Kernel E E} :
    IsUniformPowerMinorized K ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 < β ∧ ∃ ν : Measure E, IsProbabilityMeasure ν ∧
        ∀ i, IsDoeblinMinorized (K i ^ t) β ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, ht, μ, hμ_pos, hμ_fin, hμ_le⟩ := h
    have hμ_top : μ univ ≠ ⊤ := measure_ne_top μ univ
    refine ⟨t, ht, (μ univ).toReal, ENNReal.toReal_pos hμ_pos.ne' hμ_top, (μ univ)⁻¹ • μ,
      ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_pos.ne' hμ_top]⟩,
      fun i ↦ isDoeblinMinorized_iff.mpr ⟨ENNReal.toReal_nonneg,
        ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_pos.ne' hμ_top]⟩,
        fun x B hB ↦ ?_⟩⟩
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.ofReal_toReal hμ_top, ← mul_assoc,
      ENNReal.mul_inv_cancel hμ_pos.ne' hμ_top, one_mul]
    exact hμ_le i x B hB
  · obtain ⟨t, ht, β, hβ, ν, hν_prob, hD⟩ := h
    refine ⟨t, ht, ENNReal.ofReal β • ν, ?_, ⟨by simp⟩, fun i x B hB ↦ ?_⟩
    · rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_pos.mpr hβ
    · rw [_root_.smul_apply, smul_eq_mul]
      exact (hD i).le_apply x hB

/-- **Condition (c) — Uniform bounded-below density**: the family admits transition densities
`p i x` wrt a `σ`-finite measure `m` that are uniformly bounded below by `ENNReal.ofReal ε`
(`ε > 0`) on a measurable set `C` of positive `m`-measure. -/
def IsUniformBoundedBelowDensity (K : ι → Kernel E E) : Prop :=
  ∃ m : Measure E, SigmaFinite m ∧ ∃ p : ι → E → E → ℝ≥0∞,
    (∀ i x, Measurable (p i x)) ∧
    (∀ i x (B : Set E), MeasurableSet B → K i x B = ∫⁻ y in B, p i x y ∂m) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : Set E, MeasurableSet C ∧ 0 < m C ∧
      ∀ i x y, y ∈ C → ENNReal.ofReal ε ≤ p i x y

/-- Definitional unfolding of `IsUniformBoundedBelowDensity`. -/
theorem isUniformBoundedBelowDensity_def (K : ι → Kernel E E) :
    IsUniformBoundedBelowDensity K =
      (∃ m : Measure E, SigmaFinite m ∧ ∃ p : ι → E → E → ℝ≥0∞,
        (∀ i x, Measurable (p i x)) ∧
        (∀ i x (B : Set E), MeasurableSet B → K i x B = ∫⁻ y in B, p i x y ∂m) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ C : Set E, MeasurableSet C ∧ 0 < m C ∧
          ∀ i x y, y ∈ C → ENNReal.ofReal ε ≤ p i x y) := by rfl

/-- Characterization of `IsUniformBoundedBelowDensity`. -/
@[simp, grind =]
theorem isUniformBoundedBelowDensity_iff {K : ι → Kernel E E} :
    IsUniformBoundedBelowDensity K ↔
      ∃ m : Measure E, SigmaFinite m ∧ ∃ p : ι → E → E → ℝ≥0∞,
        (∀ i x, Measurable (p i x)) ∧
        (∀ i x (B : Set E), MeasurableSet B → K i x B = ∫⁻ y in B, p i x y ∂m) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ C : Set E, MeasurableSet C ∧ 0 < m C ∧
          ∀ i x y, y ∈ C → ENNReal.ofReal ε ≤ p i x y := by rfl

/-- **Condition (d) — Uniform minorized density**: the family admits transition densities `p i x`
wrt a `σ`-finite measure `m` uniformly minorized by a measurable function `p₀ : E → ℝ≥0∞` with
`0 < ∫⁻ y, p₀ y ∂m`. -/
def IsUniformMinorizedDensity (K : ι → Kernel E E) : Prop :=
  ∃ m : Measure E, SigmaFinite m ∧ ∃ p : ι → E → E → ℝ≥0∞,
    (∀ i x, Measurable (p i x)) ∧
    (∀ i x (B : Set E), MeasurableSet B → K i x B = ∫⁻ y in B, p i x y ∂m) ∧
    ∃ p₀ : E → ℝ≥0∞, Measurable p₀ ∧ 0 < ∫⁻ y, p₀ y ∂m ∧ ∀ i x y, p₀ y ≤ p i x y

/-- Definitional unfolding of `IsUniformMinorizedDensity`. -/
theorem isUniformMinorizedDensity_def (K : ι → Kernel E E) :
    IsUniformMinorizedDensity K =
      (∃ m : Measure E, SigmaFinite m ∧ ∃ p : ι → E → E → ℝ≥0∞,
        (∀ i x, Measurable (p i x)) ∧
        (∀ i x (B : Set E), MeasurableSet B → K i x B = ∫⁻ y in B, p i x y ∂m) ∧
        ∃ p₀ : E → ℝ≥0∞, Measurable p₀ ∧ 0 < ∫⁻ y, p₀ y ∂m ∧ ∀ i x y, p₀ y ≤ p i x y) := by rfl

/-- Characterization of `IsUniformMinorizedDensity`. -/
@[simp, grind =]
theorem isUniformMinorizedDensity_iff {K : ι → Kernel E E} :
    IsUniformMinorizedDensity K ↔
      ∃ m : Measure E, SigmaFinite m ∧ ∃ p : ι → E → E → ℝ≥0∞,
        (∀ i x, Measurable (p i x)) ∧
        (∀ i x (B : Set E), MeasurableSet B → K i x B = ∫⁻ y in B, p i x y ∂m) ∧
        ∃ p₀ : E → ℝ≥0∞, Measurable p₀ ∧ 0 < ∫⁻ y, p₀ y ∂m ∧ ∀ i x y, p₀ y ≤ p i x y := by rfl

/-- **Condition (e) — Uniform power majorization below mass 2**: there exist `1 ≤ t` and a measure
`μ` with `μ Set.univ < 2` such that `(K i ^ t) x B ≤ μ B` for all `i`, `x`, and measurable `B`. -/
def IsUniformPowerMajorized (K : ι → Kernel E E) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ ∃ μ : Measure E, μ univ < 2 ∧
    ∀ i x (B : Set E), MeasurableSet B → (K i ^ t) x B ≤ μ B

/-- Definitional unfolding of `IsUniformPowerMajorized`. -/
theorem isUniformPowerMajorized_def (K : ι → Kernel E E) :
    IsUniformPowerMajorized K =
      (∃ t : ℕ, 1 ≤ t ∧ ∃ μ : Measure E, μ univ < 2 ∧
        ∀ i x (B : Set E), MeasurableSet B → (K i ^ t) x B ≤ μ B) := by rfl

/-- Characterization of `IsUniformPowerMajorized`. -/
@[simp, grind =]
theorem isUniformPowerMajorized_iff {K : ι → Kernel E E} :
    IsUniformPowerMajorized K ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ μ : Measure E, μ univ < 2 ∧
        ∀ i x (B : Set E), MeasurableSet B → (K i ^ t) x B ≤ μ B := by rfl

/-- **Condition (f) — Uniform power Dobrushin contraction `< 1`**: there exist `1 ≤ t` and
`0 ≤ β < 1` such that `tvDist ((K i ^ t) x) ((K i ^ t) x') ≤ 2 * β` for all `i`, `x`, `x'`. -/
def IsUniformPowerDobrushinLtOne (K : ι → Kernel E E) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
    ∀ i x x', tvDist ((K i ^ t) x) ((K i ^ t) x') ≤ 2 * β

/-- Definitional unfolding of `IsUniformPowerDobrushinLtOne`. -/
theorem isUniformPowerDobrushinLtOne_def (K : ι → Kernel E E) :
    IsUniformPowerDobrushinLtOne K =
      (∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
        ∀ i x x', tvDist ((K i ^ t) x) ((K i ^ t) x') ≤ 2 * β) := by rfl

/-- Characterization of `IsUniformPowerDobrushinLtOne`. -/
@[simp, grind =]
theorem isUniformPowerDobrushinLtOne_iff {K : ι → Kernel E E} :
    IsUniformPowerDobrushinLtOne K ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
        ∀ i x x', tvDist ((K i ^ t) x) ((K i ^ t) x') ≤ 2 * β := by rfl

/-- Characterization of `IsUniformPowerDobrushinLtOne` via `dobrushinCoeff (K i ^ t) ≤ β`. -/
theorem isUniformPowerDobrushinLtOne_iff_dobrushinCoeff {K : ι → Kernel E E}
    [∀ i, IsMarkovKernel (K i)] :
    IsUniformPowerDobrushinLtOne K ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ i, dobrushinCoeff (K i ^ t) ≤ β := by
  simp only [isUniformPowerDobrushinLtOne_iff]
  refine ⟨fun ⟨t, ht, β, hβ0, hβ1, htv⟩ ↦ ⟨t, ht, β, hβ0, hβ1, fun i ↦ ?_⟩,
    fun ⟨t, ht, β, hβ0, hβ1, hdob⟩ ↦ ⟨t, ht, β, hβ0, hβ1, fun i x x' ↦ ?_⟩⟩
  · exact (dobrushinCoeff_le_iff hβ0).mpr (htv i)
  · exact (dobrushinCoeff_le_iff hβ0).mp (hdob i) x x'

/-- **Condition (g) — Uniform policy-dependent power minorization**: there exist `1 ≤ t` and
`β > 0` such that each `K i ^ t` satisfies global Doeblin minorization with parameter `β` and a
possibly `i`-dependent probability measure `μ_i`. -/
def IsUniformPolicyPowerMinorized (K : ι → Kernel E E) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 < β ∧ ∀ i, ∃ μ_i : Measure E, IsDoeblinMinorized (K i ^ t) β μ_i

/-- Definitional unfolding of `IsUniformPolicyPowerMinorized`. -/
theorem isUniformPolicyPowerMinorized_def (K : ι → Kernel E E) :
    IsUniformPolicyPowerMinorized K =
      (∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 < β ∧
        ∀ i, ∃ μ_i : Measure E, IsDoeblinMinorized (K i ^ t) β μ_i) := by rfl

/-- Characterization of `IsUniformPolicyPowerMinorized`. -/
@[simp, grind =]
theorem isUniformPolicyPowerMinorized_iff {K : ι → Kernel E E} :
    IsUniformPolicyPowerMinorized K ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ β : ℝ, 0 < β ∧
        ∀ i, ∃ μ_i : Measure E, IsDoeblinMinorized (K i ^ t) β μ_i := by rfl

/-- **Condition (h) — Uniform geometric ergodicity**: there exist `c > 0` and `0 ≤ β < 1` such that
each `K i` admits a probability measure `p_i` satisfying `tvDist ((K i ^ t) x) p_i ≤ c * β ^ t`
for all `t` and `x`. -/
def IsUniformGeomErgodic (K : ι → Kernel E E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
    ∀ i, ∃ p_i : Measure E, IsProbabilityMeasure p_i ∧
      ∀ t x, tvDist ((K i ^ t) x) p_i ≤ c * β ^ t

/-- Definitional unfolding of `IsUniformGeomErgodic`. -/
theorem isUniformGeomErgodic_def (K : ι → Kernel E E) :
    IsUniformGeomErgodic K =
      (∃ c : ℝ, 0 < c ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
        ∀ i, ∃ p_i : Measure E, IsProbabilityMeasure p_i ∧
          ∀ t x, tvDist ((K i ^ t) x) p_i ≤ c * β ^ t) := by rfl

/-- Characterization of `IsUniformGeomErgodic`. -/
@[simp, grind =]
theorem isUniformGeomErgodic_iff {K : ι → Kernel E E} :
    IsUniformGeomErgodic K ↔
      ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
        ∀ i, ∃ p_i : Measure E, IsProbabilityMeasure p_i ∧
          ∀ t x, tvDist ((K i ^ t) x) p_i ≤ c * β ^ t := by rfl

/-- **Condition (i) — Uniform total-variation ergodicity**: there exists a family of probability
measures `p : ι → Measure E` such that `tvDist ((K i ^ t) x) (p i) → 0` uniformly in `(i, x)` as
`t → ∞`. -/
def IsUniformErgodic (K : ι → Kernel E E) : Prop :=
  ∃ p : ι → Measure E, (∀ i, IsProbabilityMeasure (p i)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ i x, tvDist ((K i ^ t) x) (p i) < ε

/-- Definitional unfolding of `IsUniformErgodic`. -/
theorem isUniformErgodic_def (K : ι → Kernel E E) :
    IsUniformErgodic K =
      (∃ p : ι → Measure E, (∀ i, IsProbabilityMeasure (p i)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ i x, tvDist ((K i ^ t) x) (p i) < ε) := by rfl

/-- Characterization of `IsUniformErgodic`. -/
@[simp, grind =]
theorem isUniformErgodic_iff {K : ι → Kernel E E} :
    IsUniformErgodic K ↔
      ∃ p : ι → Measure E, (∀ i, IsProbabilityMeasure (p i)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ i x, tvDist ((K i ^ t) x) (p i) < ε := by rfl

/-- Supremum-limit characterization of `IsUniformErgodic` on nonempty parameter and state spaces
for Markov kernel families. -/
theorem isUniformErgodic_iff_tendsto_iSup [Nonempty ι] [Nonempty E]
    (K : ι → Kernel E E) [∀ i, IsMarkovKernel (K i)] :
    IsUniformErgodic K ↔
      ∃ p : ι → Measure E, (∀ i, IsProbabilityMeasure (p i)) ∧
        Tendsto (fun t : ℕ ↦ ⨆ (i : ι) (x : E), tvDist ((K i ^ t) x) (p i)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p, hp_prob, hlim⟩ := isUniformErgodic_iff.mp h
    refine ⟨p, hp_prob, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨T, hT⟩ := hlim (ε / 2) (half_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hbd_i (i : ι) : BddAbove (range fun x : E ↦ tvDist ((K i ^ t) x) (p i)) :=
      ⟨2, fun _ ⟨x, hx⟩ ↦ hx ▸ tvDist_le_add.trans_eq (by
        have := hp_prob i; norm_num [Measure.real, measure_univ])⟩
    have hbd : BddAbove (range fun i : ι ↦ ⨆ x : E, tvDist ((K i ^ t) x) (p i)) :=
      ⟨2, fun _ ⟨i, hi⟩ ↦ hi ▸ ciSup_le fun x ↦ tvDist_le_add.trans_eq (by
        have := hp_prob i; norm_num [Measure.real, measure_univ])⟩
    have hle : ⨆ (i : ι) (x : E), tvDist ((K i ^ t) x) (p i) ≤ ε / 2 :=
      ciSup_le fun i ↦ ciSup_le fun x ↦ (hT t ht i x).le
    have hnn : 0 ≤ ⨆ (i : ι) (x : E), tvDist ((K i ^ t) x) (p i) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      obtain ⟨x₀⟩ := ‹Nonempty E›
      exact tvDist_nonneg.trans
        ((le_ciSup (hbd_i i₀) x₀).trans (le_ciSup hbd i₀))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · obtain ⟨p, hp_prob, hlim⟩ := h
    refine isUniformErgodic_iff.mpr ⟨p, hp_prob, fun ε hε ↦ ?_⟩
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨T, fun t ht i x ↦ ?_⟩
    have hbd_i : BddAbove (range fun y : E ↦ tvDist ((K i ^ t) y) (p i)) :=
      ⟨2, fun _ ⟨y, hy⟩ ↦ hy ▸ tvDist_le_add.trans_eq (by
        have := hp_prob i; norm_num [Measure.real, measure_univ])⟩
    have hbd : BddAbove (range fun j : ι ↦ ⨆ y : E, tvDist ((K j ^ t) y) (p j)) :=
      ⟨2, fun _ ⟨j, hj⟩ ↦ hj ▸ ciSup_le fun y ↦ tvDist_le_add.trans_eq (by
        have := hp_prob j; norm_num [Measure.real, measure_univ])⟩
    have hle : tvDist ((K i ^ t) x) (p i) ≤ ⨆ (j : ι) (y : E), tvDist ((K j ^ t) y) (p j) :=
      (le_ciSup hbd_i x).trans (le_ciSup hbd i)
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero] at hlt
    exact hle.trans_lt ((le_abs_self _).trans_lt hlt)

end UniformErgodicityDefs

/-! ### 3. Implications and TFAE Equivalence (Hernández-Lerma–Montes-de-Oca–Cavazos-Cadena 1991) -/

section UniformErgodicityImplications

variable {ι E : Type*} [MeasurableSpace E]

/-- **Implication `(a) → (b)`**: uniform point minorization implies `1`-step uniform power
minorization via `ENNReal.ofReal β • Measure.dirac x₀`. -/
theorem IsUniformPointMinorized.to_isUniformPowerMinorized {K : ι → Kernel E E}
    (h : IsUniformPointMinorized K) : IsUniformPowerMinorized K := by
  obtain ⟨x₀, β, hβ, hle⟩ := isUniformPointMinorized_iff.mp h
  refine isUniformPowerMinorized_iff.mpr ⟨1, le_rfl, ENNReal.ofReal β • Measure.dirac x₀, ?_,
    ⟨by simp⟩, fun i x B hB ↦ ?_⟩
  · rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr hβ
  · rw [pow_one, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' x₀ hB]
    by_cases hx : x₀ ∈ B
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      exact (hle i x).trans (measure_mono (singleton_subset_iff.mpr hx))
    · rw [indicator_of_notMem hx, mul_zero]
      exact bot_le

/-- **Implication `(e) → (f)`**: uniform power majorization below total mass `2` implies uniform
power Dobrushin contraction strictly below `1`. -/
theorem IsUniformPowerMajorized.to_isUniformPowerDobrushinLtOne {K : ι → Kernel E E}
    [∀ i, IsMarkovKernel (K i)] (h : IsUniformPowerMajorized K) :
    IsUniformPowerDobrushinLtOne K := by
  obtain ⟨t, ht, μ, hμ_lt2, hμ_ge⟩ := isUniformPowerMajorized_iff.mp h
  have : IsFiniteMeasure μ := ⟨hμ_lt2.trans ENNReal.ofNat_lt_top⟩
  have hμ_real_lt2 : μ.real univ < 2 := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hμ_lt2
    simpa [Measure.real] using hlt
  refine isUniformPowerDobrushinLtOne_iff.mpr
    ⟨t, ht, max (μ.real univ - 1) 0, le_max_right _ _, max_lt (by linarith) zero_lt_one,
      fun i x x' ↦ ?_⟩
  have hdiv : tvDist ((K i ^ t) x) ((K i ^ t) x') / 2 ≤ max (μ.real univ - 1) 0 := by
    refine (tvDist_div_two_le_iff (by simp) (le_max_right _ _)).mpr fun B hB ↦ ?_
    have hle1 : ((K i ^ t) x).real B ≤ μ.real B :=
      ENNReal.toReal_mono (measure_ne_top μ B) (hμ_ge i x B hB)
    have hle2 : ((K i ^ t) x').real Bᶜ ≤ μ.real Bᶜ :=
      ENNReal.toReal_mono (measure_ne_top μ Bᶜ) (hμ_ge i x' Bᶜ hB.compl)
    have hle1' : ((K i ^ t) x').real B ≤ μ.real B :=
      ENNReal.toReal_mono (measure_ne_top μ B) (hμ_ge i x' B hB)
    have hle2' : ((K i ^ t) x).real Bᶜ ≤ μ.real Bᶜ :=
      ENNReal.toReal_mono (measure_ne_top μ Bᶜ) (hμ_ge i x Bᶜ hB.compl)
    have hprob1 : ((K i ^ t) x).real B + ((K i ^ t) x).real Bᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := (K i ^ t) x) hB
    have hprob2 : ((K i ^ t) x').real B + ((K i ^ t) x').real Bᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := (K i ^ t) x') hB
    have hμ_sum : μ.real B + μ.real Bᶜ = μ.real univ := measureReal_add_measureReal_compl hB
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have : ((K i ^ t) x).real B - ((K i ^ t) x').real B ≤ μ.real univ - 1 := by linarith
      exact this.trans (le_max_left _ _)
    · have : ((K i ^ t) x').real B - ((K i ^ t) x).real B ≤ μ.real univ - 1 := by linarith
      exact this.trans (le_max_left _ _)
  linarith

/-- **Implication `(c) → (d)`**: a uniform density lower bound `ENNReal.ofReal ε` on a positive
measurable set `C` yields a uniform minorizing density
`p₀ = C.indicator (fun _ ↦ ENNReal.ofReal ε)`. -/
theorem IsUniformBoundedBelowDensity.to_isUniformMinorizedDensity {K : ι → Kernel E E}
    (h : IsUniformBoundedBelowDensity K) : IsUniformMinorizedDensity K := by
  obtain ⟨m, hm, p, hp_meas, hp_eq, ε, hε, C, hC_meas, hmC, hp_ge⟩ :=
    isUniformBoundedBelowDensity_iff.mp h
  refine isUniformMinorizedDensity_iff.mpr
    ⟨m, hm, p, hp_meas, hp_eq, C.indicator (fun _ ↦ ENNReal.ofReal ε),
      measurable_const.indicator hC_meas, ?_, fun i x y ↦ ?_⟩
  · rw [lintegral_indicator_const hC_meas]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' hmC.ne'
  · by_cases hy : y ∈ C
    · rw [indicator_of_mem hy]; exact hp_ge i x y hy
    · rw [indicator_of_notMem hy]; exact bot_le

/-- **Implication `(d) → (b)`**: a uniform minorizing density wrt a `σ`-finite measure `m` yields
`1`-step uniform power minorization by truncating `p₀` onto a finite-`m`-measure exhaustion set. -/
theorem IsUniformMinorizedDensity.to_isUniformPowerMinorized {K : ι → Kernel E E}
    (h : IsUniformMinorizedDensity K) : IsUniformPowerMinorized K := by
  obtain ⟨m, hm, p, _, hp_eq, p₀, hp₀_meas, hp₀_pos, hp₀_le⟩ :=
    isUniformMinorizedDensity_iff.mp h
  have hex : ∃ n : ℕ, 0 < ∫⁻ y in spanningSets m n, p₀ y ∂m := by
    by_contra! hall
    have h0 : m.withDensity p₀ univ = 0 := by
      rw [← iUnion_spanningSets m]
      refine measure_iUnion_null fun n ↦ ?_
      rw [withDensity_apply _ (measurableSet_spanningSets m n)]
      exact le_antisymm (hall n) bot_le
    rw [withDensity_apply _ .univ, setLIntegral_univ] at h0
    exact hp₀_pos.ne' h0
  obtain ⟨n, hn_pos⟩ := hex
  let A : Set E := spanningSets m n
  have hA_meas : MeasurableSet A := measurableSet_spanningSets m n
  let q : E → ℝ≥0∞ := A.indicator (fun y ↦ min (p₀ y) 1)
  have hq_meas : Measurable q := (hp₀_meas.min measurable_const).indicator hA_meas
  refine isUniformPowerMinorized_iff.mpr ⟨1, le_rfl, m.withDensity q, ?_, ⟨?_⟩, fun i x B hB ↦ ?_⟩
  · rw [withDensity_apply _ .univ, setLIntegral_univ]
    by_contra! h0
    have hq_ae : ∀ᵐ y ∂m, q y = 0 := (lintegral_eq_zero_iff hq_meas).mp (le_antisymm h0 bot_le)
    have hp_zero : ∫⁻ y in A, p₀ y ∂m = 0 := by
      refine (lintegral_eq_zero_iff' hp₀_meas.aemeasurable).mpr ?_
      filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hq_ae] with y hyA hqy
      have hmin : min (p₀ y) 1 = 0 := by simpa [q, indicator_of_mem hyA] using hqy
      rcases min_cases (p₀ y) (1 : ℝ≥0∞) with ⟨hpy, _⟩ | ⟨h1, _⟩
      · exact hpy ▸ hmin
      · exact absurd (h1.symm.trans hmin) one_ne_zero
    exact hn_pos.ne' hp_zero
  · rw [withDensity_apply _ .univ, setLIntegral_univ]
    calc ∫⁻ y, q y ∂m ≤ ∫⁻ y, A.indicator 1 y ∂m :=
          lintegral_mono fun y ↦ by
            by_cases hy : y ∈ A <;> simp [q, hy]
      _ = m A := lintegral_indicator_one hA_meas
      _ < ⊤ := measure_spanningSets_lt_top m n
  · rw [pow_one, withDensity_apply _ hB, hp_eq i x B hB]
    refine setLIntegral_mono' hB fun y _ ↦ ?_
    calc q y ≤ p₀ y := by by_cases hy : y ∈ A <;> simp [q, hy]
      _ ≤ p i x y := hp₀_le i x y

/-- **Implication `(b) → (g)`**: uniform power minorization implies uniform policy-dependent power
minorization. -/
theorem IsUniformPowerMinorized.to_isUniformPolicyPowerMinorized {K : ι → Kernel E E}
    (h : IsUniformPowerMinorized K) : IsUniformPolicyPowerMinorized K := by
  obtain ⟨t, ht, β, hβ, ν, _, hD⟩ := isUniformPowerMinorized_iff_doeblin.mp h
  exact isUniformPolicyPowerMinorized_iff.mpr ⟨t, ht, β, hβ, fun i ↦ ⟨ν, hD i⟩⟩

/-- **Implication `(g) → (f)`**: uniform policy-dependent power minorization implies uniform power
Dobrushin contraction strictly below `1`. -/
theorem IsUniformPolicyPowerMinorized.to_isUniformPowerDobrushinLtOne {K : ι → Kernel E E}
    [∀ i, IsMarkovKernel (K i)] (h : IsUniformPolicyPowerMinorized K) :
    IsUniformPowerDobrushinLtOne K := by
  obtain ⟨t, ht, β, hβ, hD⟩ := isUniformPolicyPowerMinorized_iff.mp h
  refine isUniformPowerDobrushinLtOne_iff.mpr
    ⟨t, ht, max (1 - β) 0, le_max_right _ _, max_lt (by linarith) zero_lt_one,
      fun i x x' ↦ ?_⟩
  obtain ⟨μ_i, hD_i⟩ := hD i
  exact (hD_i.tvDist_le x x').trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)

/-- **Implication `(b) → (f)`**: uniform power minorization implies uniform power Dobrushin
contraction strictly below `1`. -/
theorem IsUniformPowerMinorized.to_isUniformPowerDobrushinLtOne {K : ι → Kernel E E}
    [∀ i, IsMarkovKernel (K i)] (h : IsUniformPowerMinorized K) :
    IsUniformPowerDobrushinLtOne K :=
  h.to_isUniformPolicyPowerMinorized.to_isUniformPowerDobrushinLtOne

private lemma isPseudoMinorized_of_tvDist_le {κ : Kernel E E} [IsMarkovKernel κ] {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (htv : ∀ x y : E, tvDist (κ x) (κ y) ≤ 2 * β) :
    IsPseudoMinorized κ (1 - β)
      (fun x y ↦ ((κ x ⊓ κ y) univ)⁻¹ • (κ x ⊓ κ y)) := by
  have hinf_ge (x y : E) : ENNReal.ofReal (1 - β) ≤ (κ x ⊓ κ y) univ := by
    have hetv : etvDist (κ x) (κ y) ≤ 2 * ENNReal.ofReal β := by
      rw [← ofReal_tvDist, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (htv x y)
    rw [etvDist_eq_two_mul_univ_sub_inf_univ (by simp), measure_univ] at hetv
    have hsub := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hetv
    have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal β ≤ 1 - (1 - (κ x ⊓ κ y) univ) :=
      tsub_le_tsub_left hsub 1
    have hinf_le1 : (κ x ⊓ κ y) univ ≤ 1 :=
      (Measure.measure_mono_left inf_le_left univ).trans_eq measure_univ
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hinf_le1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hβ0] at h1
    exact h1
  refine isPseudoMinorized_iff.mpr ⟨sub_nonneg.mpr hβ1.le, fun x y ↦ ?_, fun x y B _ ↦ ?_⟩
  · have hpos : (κ x ⊓ κ y) univ ≠ 0 :=
      ((ENNReal.ofReal_pos.mpr (sub_pos.mpr hβ1)).trans_le (hinf_ge x y)).ne'
    have htop : (κ x ⊓ κ y) univ ≠ ⊤ :=
      ((Measure.measure_mono_left inf_le_left univ).trans_lt (measure_lt_top (κ x) univ)).ne
    exact ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos htop]⟩
  · have hpos : (κ x ⊓ κ y) univ ≠ 0 :=
      ((ENNReal.ofReal_pos.mpr (sub_pos.mpr hβ1)).trans_le (hinf_ge x y)).ne'
    have htop : (κ x ⊓ κ y) univ ≠ ⊤ :=
      ((Measure.measure_mono_left inf_le_left univ).trans_lt (measure_lt_top (κ x) univ)).ne
    rw [_root_.smul_apply, smul_eq_mul, ← mul_assoc]
    have hle1 : ENNReal.ofReal (1 - β) * ((κ x ⊓ κ y) univ)⁻¹ ≤ 1 := by
      calc ENNReal.ofReal (1 - β) * ((κ x ⊓ κ y) univ)⁻¹
          ≤ (κ x ⊓ κ y) univ * ((κ x ⊓ κ y) univ)⁻¹ := by gcongr; exact hinf_ge x y
        _ = 1 := ENNReal.mul_inv_cancel hpos htop
    have hleft : ENNReal.ofReal (1 - β) * ((κ x ⊓ κ y) univ)⁻¹ * (κ x ⊓ κ y) B ≤ κ x B := by
      calc ENNReal.ofReal (1 - β) * ((κ x ⊓ κ y) univ)⁻¹ * (κ x ⊓ κ y) B
          ≤ 1 * (κ x ⊓ κ y) B := by gcongr
        _ = (κ x ⊓ κ y) B := one_mul _
        _ ≤ κ x B := Measure.measure_mono_left inf_le_left B
    have hright : ENNReal.ofReal (1 - β) * ((κ x ⊓ κ y) univ)⁻¹ * (κ x ⊓ κ y) B ≤ κ y B := by
      calc ENNReal.ofReal (1 - β) * ((κ x ⊓ κ y) univ)⁻¹ * (κ x ⊓ κ y) B
          ≤ 1 * (κ x ⊓ κ y) B := by gcongr
        _ = (κ x ⊓ κ y) B := one_mul _
        _ ≤ κ y B := Measure.measure_mono_left inf_le_right B
    exact ⟨hleft, hright⟩

/-- **Implication `(f) → (h)`**: on a nonempty state space, uniform power Dobrushin contraction
strictly below `1` implies uniform geometric ergodicity. -/
theorem IsUniformPowerDobrushinLtOne.to_isUniformGeomErgodic [Nonempty E] {K : ι → Kernel E E}
    [∀ i, IsMarkovKernel (K i)] (h : IsUniformPowerDobrushinLtOne K) : IsUniformGeomErgodic K := by
  obtain ⟨t₀, ht₀, β, hβ0, hβ1, htv⟩ := isUniformPowerDobrushinLtOne_iff.mp h
  have hps (i : ι) : IsPseudoMinorized (K i ^ t₀) (1 - β)
      (fun x y ↦ (((K i ^ t₀) x ⊓ (K i ^ t₀) y) univ)⁻¹ • ((K i ^ t₀) x ⊓ (K i ^ t₀) y)) :=
    isPseudoMinorized_of_tvDist_le hβ0 hβ1 (htv i)
  have hex_inv (i : ι) : ∃ p_i : Measure E,
      IsProbabilityMeasure p_i ∧ (K i).Invariant p_i ∧
        ∀ t x, tvDist ((K i ^ t) x) p_i ≤ 2 * β ^ (t / t₀) := by
    obtain ⟨p_i, ⟨hp_prob, hp_inv⟩, _⟩ :=
      (hps i).existsUnique_invariant_pow (Nat.succ_le_iff.mp ht₀) (sub_pos.mpr hβ1)
    refine ⟨p_i, hp_prob, hp_inv, fun t x ↦ ?_⟩
    have hdiv :=
      (hps i).tvDist_div_two_pow_comp_invariant_le_of_pow (μ := Measure.dirac x) hp_inv t
    rw [Measure.dirac_bind (K i ^ t).measurable x, sub_sub_cancel] at hdiv
    linarith
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · refine isUniformGeomErgodic_iff.mpr ⟨2 * (2 : ℝ) ^ t₀, by positivity, 1 / 2, by norm_num,
      by norm_num, fun i ↦ ?_⟩
    obtain ⟨p_i, hp_prob, _, hp_bd⟩ := hex_inv i
    refine ⟨p_i, hp_prob, fun t x ↦ ?_⟩
    have hbd := hp_bd t x
    by_cases ht : t₀ ≤ t
    · rw [zero_pow (Nat.div_pos ht ht₀).ne', mul_zero] at hbd
      exact hbd.trans (by positivity)
    · have hlt : t < t₀ := not_le.mp ht
      have htv2 : tvDist ((K i ^ t) x) p_i ≤ 2 :=
        tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
      have hpows : (1 : ℝ) ≤ (2 : ℝ) ^ t₀ * (1 / 2 : ℝ) ^ t := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hlt.le
      nlinarith
  · let ρ : ℝ := β ^ ((t₀ : ℝ)⁻¹)
    have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hβ0 _
    have hρ1 : ρ < 1 := Real.rpow_lt_one hβ0 hβ1 (inv_pos.mpr ht₀_pos)
    refine isUniformGeomErgodic_iff.mpr ⟨2 / β, by positivity, ρ, hρ0, hρ1, fun i ↦ ?_⟩
    obtain ⟨p_i, hp_prob, _, hp_bd⟩ := hex_inv i
    refine ⟨p_i, hp_prob, fun t x ↦ ?_⟩
    have hdiv_ge : (t : ℝ) / (t₀ : ℝ) - 1 ≤ ((t / t₀ : ℕ) : ℝ) := by
      have hreal : (t : ℝ) < (t₀ : ℝ) * (((t / t₀ : ℕ) : ℝ) + 1) := by
        exact_mod_cast (show t < t₀ * (t / t₀ + 1) by
          have := Nat.mod_lt t ht₀; have := Nat.div_add_mod t t₀; linarith)
      rw [sub_le_iff_le_add, div_le_iff₀ ht₀_pos]
      linarith
    have hrpow : β ^ (t / t₀) ≤ β⁻¹ * ρ ^ t := by
      rw [← Real.rpow_natCast β (t / t₀),
        show ρ ^ t = β ^ ((t : ℝ) / (t₀ : ℝ)) by
          dsimp only [ρ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0, inv_mul_eq_div],
        ← Real.rpow_neg_one β, ← Real.rpow_add hβ_pos]
      refine Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ1.le ?_
      linarith
    calc tvDist ((K i ^ t) x) p_i ≤ 2 * β ^ (t / t₀) := hp_bd t x
      _ ≤ 2 * (β⁻¹ * ρ ^ t) := mul_le_mul_of_nonneg_left hrpow zero_le_two
      _ = 2 / β * ρ ^ t := by ring

/-- **Implication `(h) → (i)`**: uniform geometric ergodicity implies uniform total-variation
ergodicity. -/
theorem IsUniformGeomErgodic.to_isUniformErgodic {K : ι → Kernel E E}
    (h : IsUniformGeomErgodic K) : IsUniformErgodic K := by
  classical
  obtain ⟨c, hc, β, hβ0, hβ1, hfam⟩ := isUniformGeomErgodic_iff.mp h
  choose p hp_prob hp_bd using hfam
  refine isUniformErgodic_iff.mpr ⟨p, hp_prob, fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun t : ℕ ↦ c * β ^ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul c
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨T, fun t ht i x ↦ (hp_bd i t x).trans_lt ?_⟩
  have hdist := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hc.le (pow_nonneg hβ0 t))] at hdist
  exact hdist

private lemma abs_one_sub_add_one_sub (u : ℝ) : |1 - u| + (1 - u) = 2 * (1 - min u 1) := by
  rcases le_total u 1 with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr hu), min_eq_left hu]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hu), min_eq_right hu]; ring

private lemma exists_doeblinMinorized_two_mul_of_tvDist_le
    [MeasurableSpace.CountableOrCountablyGenerated E E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (htv : ∀ x : E, tvDist (κ x) π ≤ 1 / 4) :
    ∃ μ : Measure E, IsDoeblinMinorized (κ ^ 2) (9 / 32) μ := by
  let η : Kernel E E := Kernel.const E π
  let r : E → E → ℝ≥0∞ := Kernel.rnDeriv κ η
  have hr_meas : Measurable (Function.uncurry r) := Kernel.measurable_rnDeriv κ η
  let f : E → E → ℝ := fun x y ↦ min (r x y).toReal 1
  have hf_meas : Measurable (Function.uncurry f) := hr_meas.ennreal_toReal.min measurable_const
  have hf_nn (x y : E) : 0 ≤ f x y := le_min ENNReal.toReal_nonneg zero_le_one
  have hf_le1 (x y : E) : f x y ≤ 1 := min_le_right _ _
  have hf_meas_l (x : E) : Measurable (f x) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have hf_int_l (x : E) : Integrable (f x) π :=
    Integrable.of_bound (hf_meas_l x).aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x y)]; exact hf_le1 x y)
  let F : E → E → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (f x y)
  have hF_meas : Measurable (Function.uncurry F) := hf_meas.ennreal_ofReal
  have hF_le_r (x y : E) : F x y ≤ r x y := by
    by_cases htop : r x y = ⊤
    · simp [htop]
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal htop)
  have hwd_le (x : E) : π.withDensity (F x) ≤ κ x := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [withDensity_apply _ hB]
    exact (setLIntegral_mono' hB fun y _ ↦ hF_le_r x y).trans
      (by simpa [η] using Kernel.setLIntegral_rnDeriv_le (κ := κ) (η := η) (a := x) hB)
  have hf_int_ge (x : E) : 7 / 8 ≤ ∫ y, f x y ∂π := by
    have hr_ae : r x =ᵐ[π] (κ x).rnDeriv π := by
      simpa [r, η] using Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)
    have hint_rn : Integrable (fun y ↦ ((κ x).rnDeriv π y).toReal) π :=
      integrable_toReal_of_lintegral_ne_top
        (Measure.measurable_rnDeriv (κ x) π).aemeasurable
        ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top (κ x) univ)).ne
    have hsing : ((κ x).singularPart π).real univ =
        ∫ y, (1 - ((κ x).rnDeriv π y).toReal) ∂π := by
      have h1 := Measure.integral_toReal_rnDeriv' (μ := κ x) (ν := π)
      rw [show (κ x).real univ = 1 from probReal_univ] at h1
      rw [integral_sub (integrable_const (1 : ℝ)) hint_rn, integral_const,
        show π.real univ = 1 from probReal_univ, smul_eq_mul, mul_one, h1]
      ring
    have htv_eq : tvDist (κ x) π = ∫ y, (2 * (1 - f x y)) ∂π := by
      have hadd := integral_add (μ := π)
        (f := fun y ↦ |1 - ((κ x).rnDeriv π y).toReal|)
        (g := fun y ↦ 1 - ((κ x).rnDeriv π y).toReal)
        (((integrable_const (1 : ℝ)).sub hint_rn).abs)
        ((integrable_const (1 : ℝ)).sub hint_rn)
      rw [tvDist_eq_integral_abs_rnDeriv_add_singularPart, hsing, ← hadd]
      refine integral_congr_ae (hr_ae.mono fun y hy ↦ ?_)
      simp only [f, ← hy, abs_one_sub_add_one_sub]
    rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) (hf_int_l x),
      integral_const, probReal_univ, smul_eq_mul, mul_one] at htv_eq
    linarith [htv x]
  let h_enn : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, F y z ∂π
  have hh_enn_meas : Measurable h_enn := hF_meas.lintegral_prod_left'
  let h_fn : E → ℝ := fun z ↦ (h_enn z).toReal
  have hh_meas : Measurable h_fn := hh_enn_meas.ennreal_toReal
  have hh_eq (z : E) : h_fn z = ∫ y, f y z ∂π := by
    have hf_meas_r : Measurable (fun y ↦ f y z) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    have hf_int_r : Integrable (fun y ↦ f y z) π :=
      Integrable.of_bound hf_meas_r.aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y z)]; exact hf_le1 y z)
    dsimp only [h_fn, h_enn, F]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int_r (.of_forall fun y ↦ hf_nn y z),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hf_nn y z)]
  have hh_nn (z : E) : 0 ≤ h_fn z := ENNReal.toReal_nonneg
  have hh_le1 (z : E) : h_fn z ≤ 1 := by
    rw [hh_eq z]
    have hm_r : StronglyMeasurable (fun y ↦ f y z) :=
      (hf_meas.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hf_int_r : Integrable (fun y ↦ f y z) π :=
      Integrable.of_bound hm_r.aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y z)]; exact hf_le1 y z)
    exact (integral_mono hf_int_r (integrable_const (1 : ℝ)) fun y ↦ hf_le1 y z).trans_eq
      (by simp [probReal_univ])
  have hh_int : Integrable h_fn π :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn z)]; exact hh_le1 z)
  have hh_mean : 7 / 8 ≤ ∫ z, h_fn z ∂π := by
    have hf_prod_int : Integrable (Function.uncurry f) (π.prod π) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (.of_forall fun ⟨x, y⟩ ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x y)]; exact hf_le1 x y)
    have hswap : ∫ z, (∫ y, f y z ∂π) ∂π = ∫ y, (∫ z, f y z ∂π) ∂π :=
      (integral_integral_swap hf_prod_int).symm
    simp_rw [hh_eq, hswap]
    have hge_int : (7 / 8 : ℝ) = ∫ _, (7 / 8 : ℝ) ∂π := by simp [probReal_univ]
    rw [hge_int]
    exact integral_mono (integrable_const (7 / 8 : ℝ)) hf_prod_int.integral_prod_left
      fun y ↦ hf_int_ge y
  let G : Set E := {z : E | 1 / 2 ≤ h_fn z}
  have hG_meas : MeasurableSet G := measurableSet_le measurable_const hh_meas
  have hπG : 3 / 4 ≤ π.real G := by
    have hcompl_bd : (1 / 2 : ℝ) * π.real Gᶜ ≤ 1 / 8 := by
      have hset : (1 / 2 : ℝ) * π.real Gᶜ = ∫ _ in Gᶜ, (1 / 2 : ℝ) ∂π := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc (1 / 2 : ℝ) * π.real Gᶜ
          = ∫ _ in Gᶜ, (1 / 2 : ℝ) ∂π := hset
        _ ≤ ∫ z in Gᶜ, (1 - h_fn z) ∂π := by
            refine setIntegral_mono_on (integrable_const (1 / 2 : ℝ)).integrableOn
              ((integrable_const (1 : ℝ)).sub hh_int).integrableOn hG_meas.compl fun z hz ↦ ?_
            have hlt : h_fn z < 1 / 2 := not_le.mp hz
            linarith
        _ ≤ ∫ z, (1 - h_fn z) ∂π :=
            setIntegral_le_integral ((integrable_const (1 : ℝ)).sub hh_int)
              (.of_forall fun z ↦ sub_nonneg.mpr (hh_le1 z))
        _ = 1 - ∫ z, h_fn z ∂π := by
            rw [integral_sub (integrable_const (1 : ℝ)) hh_int, integral_const, probReal_univ,
              smul_eq_mul, mul_one]
        _ ≤ 1 / 8 := by linarith
    have hsum : π.real G + π.real Gᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := π) hG_meas
    linarith
  have hπG_enn : ENNReal.ofReal (3 / 4) ≤ π G := by
    have hof := ENNReal.ofReal_le_ofReal hπG
    rwa [ofReal_measureReal] at hof
  have hπG_ne0 : π G ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4)).trans_le hπG_enn).ne'
  have hπG_top : π G ≠ ⊤ := measure_ne_top π G
  let μ : Measure E := (π G)⁻¹ • π.restrict G
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply .univ, univ_inter,
      ENNReal.inv_mul_cancel hπG_ne0 hπG_top]⟩
  refine ⟨μ, isDoeblinMinorized_iff.mpr ⟨by norm_num, hμ_prob, fun x B hB ↦ ?_⟩⟩
  have hpow2 : (κ ^ 2 : Kernel E E) = κ ∘ₖ κ := by
    simpa only [pow_one] using Kernel.pow_add κ 1 1
  have hstep1 : (κ ^ 2) x B ≥ ∫⁻ y, (∫⁻ z in B, F y z ∂π) ∂(κ x) := by
    rw [hpow2, Kernel.comp_apply' _ _ _ hB]
    refine lintegral_mono fun y ↦ ?_
    simpa only [withDensity_apply _ hB] using Measure.measure_mono_left (hwd_le y) B
  have hstep2 : ∫⁻ y, (∫⁻ z in B, F y z ∂π) ∂(κ x) ≥
      ∫⁻ y, (∫⁻ z in B, F y z ∂π) ∂(π.withDensity (F x)) :=
    lintegral_mono' (hwd_le x) le_rfl
  have hF_l (y : E) : Measurable (F y) := hF_meas.comp (measurable_const.prodMk measurable_id)
  have hF_int_meas : Measurable (fun y ↦ ∫⁻ z in B, F y z ∂π) := hF_meas.lintegral_prod_right'
  have hstep3 : ∫⁻ y, (∫⁻ z in B, F y z ∂π) ∂(π.withDensity (F x)) =
      ∫⁻ z in B, (∫⁻ y, F x y * F y z ∂π) ∂π := by
    rw [lintegral_withDensity_eq_lintegral_mul π (hF_l x) hF_int_meas]
    have hmul_in (y : E) : F x y * ∫⁻ z in B, F y z ∂π = ∫⁻ z in B, F x y * F y z ∂π :=
      (lintegral_const_mul _ (hF_l y)).symm
    simp_rw [Pi.mul_apply, hmul_in]
    have hprod_m : Measurable (Function.uncurry fun y z ↦ F x y * F y z) :=
      ((hF_l x).comp measurable_fst).mul hF_meas
    exact lintegral_lintegral_swap hprod_m.aemeasurable
  have hstep4 : ∫⁻ z in B, (∫⁻ y, F x y * F y z ∂π) ∂π ≥
      ∫⁻ z in B ∩ G, ENNReal.ofReal (3 / 8) ∂π := by
    calc ∫⁻ z in B ∩ G, ENNReal.ofReal (3 / 8) ∂π
        ≤ ∫⁻ z in B ∩ G, (∫⁻ y, F x y * F y z ∂π) ∂π := by
          refine setLIntegral_mono' (hB.inter hG_meas) fun z hz ↦ ?_
          have hzG : 1 / 2 ≤ h_fn z := hz.2
          have hprod_meas : Measurable (fun y ↦ f x y * f y z) :=
            (hf_meas_l x).mul (hf_meas.comp (measurable_id.prodMk measurable_const))
          have hprod_int : Integrable (fun y ↦ f x y * f y z) π :=
            Integrable.of_bound hprod_meas.aestronglyMeasurable 1 (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn x y) (hf_nn y z))]
              exact (mul_le_mul_of_nonneg_right (hf_le1 x y) (hf_nn y z)).trans
                ((one_mul _).trans_le (hf_le1 y z)))
          have hF_mul_eq : (fun y ↦ F x y * F y z) = fun y ↦ ENNReal.ofReal (f x y * f y z) := by
            ext y; exact (ENNReal.ofReal_mul (hf_nn x y)).symm
          rw [hF_mul_eq, ← ofReal_integral_eq_lintegral_ofReal hprod_int
            (.of_forall fun y ↦ mul_nonneg (hf_nn x y) (hf_nn y z))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpt (y : E) : f x y + f y z - 1 ≤ f x y * f y z := by
            nlinarith [hf_le1 x y, hf_le1 y z]
          have hm_r : StronglyMeasurable (fun y ↦ f y z) :=
            (hf_meas.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
          have hf_r_int : Integrable (fun y ↦ f y z) π :=
            Integrable.of_bound hm_r.aestronglyMeasurable 1 (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y z)]; exact hf_le1 y z)
          have hsub_int : Integrable (fun y ↦ f x y + f y z - 1) π :=
            ((hf_int_l x).add hf_r_int).sub (integrable_const (1 : ℝ))
          have hmono_int := integral_mono hsub_int hprod_int hpt
          have hsub_eq := integral_sub (μ := π) (f := fun y ↦ f x y + f y z)
            (g := fun _ ↦ (1 : ℝ)) ((hf_int_l x).add hf_r_int) (integrable_const (1 : ℝ))
          have hadd_eq := integral_add (μ := π) (f := f x) (g := fun y ↦ f y z)
            (hf_int_l x) hf_r_int
          have h1_eq : ∫ _, (1 : ℝ) ∂π = 1 := by simp [probReal_univ]
          change ∫ y, ((f x y + f y z) - 1) ∂π ≤ ∫ y, f x y * f y z ∂π at hmono_int
          linarith [hf_int_ge x, hh_eq z]
      _ ≤ ∫⁻ z in B, (∫⁻ y, F x y * F y z ∂π) ∂π := lintegral_mono_set inter_subset_left
  have hstep5 : ∫⁻ _ in B ∩ G, ENNReal.ofReal (3 / 8) ∂π =
      ENNReal.ofReal (3 / 8) * π (B ∩ G) := setLIntegral_const (B ∩ G) _
  have hcomb : ENNReal.ofReal (3 / 8) * π (B ∩ G) ≤ (κ ^ 2) x B :=
    hstep5.symm.trans_le (hstep4.trans (hstep3.symm.trans_le (hstep2.trans hstep1)))
  calc ENNReal.ofReal (9 / 32) * μ B
      = (ENNReal.ofReal (3 / 8) * ENNReal.ofReal (3 / 4)) * ((π G)⁻¹ * π (B ∩ G)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), show (3 / 8 : ℝ) * (3 / 4) = 9 / 32 by norm_num,
            _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    _ ≤ (ENNReal.ofReal (3 / 8) * π G) * ((π G)⁻¹ * π (B ∩ G)) := by gcongr
    _ = ENNReal.ofReal (3 / 8) * π (B ∩ G) := by
          rw [mul_assoc, ← mul_assoc (π G), ENNReal.mul_inv_cancel hπG_ne0 hπG_top, one_mul]
    _ ≤ (κ ^ 2) x B := hcomb

/-- **Implication `(i) → (g)`**: on a countable or countably generated measurable space, uniform
total-variation ergodicity implies uniform policy-dependent power minorization (`2 * t` steps,
constant `9 / 32`). -/
theorem IsUniformErgodic.to_isUniformPolicyPowerMinorized
    [MeasurableSpace.CountableOrCountablyGenerated E E] {K : ι → Kernel E E}
    [∀ i, IsMarkovKernel (K i)] (h : IsUniformErgodic K) : IsUniformPolicyPowerMinorized K := by
  obtain ⟨p, hp_prob, hlim⟩ := isUniformErgodic_iff.mp h
  obtain ⟨T, hT⟩ := hlim (1 / 4) (by norm_num)
  let t : ℕ := max T 1
  have ht1 : 1 ≤ t := le_max_right T 1
  have htT : T ≤ t := le_max_left T 1
  refine isUniformPolicyPowerMinorized_iff.mpr ⟨2 * t, by omega, 9 / 32, by norm_num, fun i ↦ ?_⟩
  have := hp_prob i
  have hpow : K i ^ (2 * t) = (K i ^ t) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow]
  exact exists_doeblinMinorized_two_mul_of_tvDist_le fun x ↦ (hT t htT i x).le

/-- **Hernández-Lerma–Montes-de-Oca–Cavazos-Cadena (1991, Theorem 3.2) four-way equivalence**:
on a nonempty countable or countably generated measurable space, conditions `(f)`
(`IsUniformPowerDobrushinLtOne`), `(g)` (`IsUniformPolicyPowerMinorized`), `(h)`
(`IsUniformGeomErgodic`), and `(i)` (`IsUniformErgodic`) are mutually equivalent. -/
theorem tfae_uniformErgodicity [Nonempty E] [MeasurableSpace.CountableOrCountablyGenerated E E]
    (K : ι → Kernel E E) [∀ i, IsMarkovKernel (K i)] :
    [IsUniformPowerDobrushinLtOne K,
      IsUniformPolicyPowerMinorized K,
      IsUniformGeomErgodic K,
      IsUniformErgodic K].TFAE := by
  tfae_have 1 → 3 := IsUniformPowerDobrushinLtOne.to_isUniformGeomErgodic
  tfae_have 3 → 4 := IsUniformGeomErgodic.to_isUniformErgodic
  tfae_have 4 → 2 := IsUniformErgodic.to_isUniformPolicyPowerMinorized
  tfae_have 2 → 1 := IsUniformPolicyPowerMinorized.to_isUniformPowerDobrushinLtOne
  tfae_finish

end UniformErgodicityImplications

/-! ### 4. Concrete Positive and Separation Witnesses on `Bool` -/

section UniformErgodicityWitnesses

/-- Any uniformly minorized family of `resetMixtureKernel` transitions (`0 < δ ≤ ε i`) satisfies
condition `(a)` (`IsUniformPointMinorized`). -/
theorem isUniformPointMinorized_resetMixtureKernel {ι E : Type*} [MeasurableSpace E] (x₀ : E)
    {ε : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (hε : ∀ i, δ ≤ ε i) :
    IsUniformPointMinorized (fun i : ι ↦ resetMixtureKernel (ε i) (Measure.dirac x₀)) := by
  refine isUniformPointMinorized_iff.mpr ⟨x₀, δ, hδ, fun i x ↦ ?_⟩
  rw [resetMixtureKernel_apply', Measure.dirac_apply_of_mem (mem_singleton x₀), mul_one]
  exact (ENNReal.ofReal_le_ofReal (hε i)).trans le_add_self

private lemma const_dirac_pow_eq {E : Type*} [MeasurableSpace E] (y : E) {t : ℕ} (ht : 1 ≤ t) :
    (Kernel.const E (Measure.dirac y)) ^ t = Kernel.const E (Measure.dirac y) := by
  induction t, ht using Nat.le_induction with
  | base => exact pow_one _
  | succ k hk ih =>
    rw [Kernel.pow_add, pow_one, ih]
    exact Kernel.const_comp' (Measure.dirac y) (Kernel.const E (Measure.dirac y))

section DiracBoolSeparation

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` satisfies `(f)`. -/
theorem isUniformPowerDobrushinLtOne_const_dirac_bool :
    IsUniformPowerDobrushinLtOne (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) := by
  refine isUniformPowerDobrushinLtOne_iff.mpr ⟨1, le_rfl, 0, le_rfl, zero_lt_one, fun i x x' ↦ ?_⟩
  simp [pow_one, Kernel.const_apply]

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` satisfies `(h)`. -/
theorem isUniformGeomErgodic_const_dirac_bool :
    IsUniformGeomErgodic (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) :=
  isUniformPowerDobrushinLtOne_const_dirac_bool.to_isUniformGeomErgodic

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` satisfies `(i)`. -/
theorem isUniformErgodic_const_dirac_bool :
    IsUniformErgodic (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) :=
  isUniformGeomErgodic_const_dirac_bool.to_isUniformErgodic

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` satisfies `(g)`. -/
theorem isUniformPolicyPowerMinorized_const_dirac_bool :
    IsUniformPolicyPowerMinorized (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) :=
  isUniformErgodic_const_dirac_bool.to_isUniformPolicyPowerMinorized

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` fails `(b)`
(`IsUniformPowerMinorized`). -/
theorem not_isUniformPowerMinorized_const_dirac_bool :
    ¬ IsUniformPowerMinorized (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) := by
  intro h
  obtain ⟨t, ht, μ, hμ_pos, _, hμ_le⟩ := isUniformPowerMinorized_iff.mp h
  have hfalse : μ ({false} : Set Bool) = 0 := by
    have hle := hμ_le true true {false} (measurableSet_singleton false)
    rw [const_dirac_pow_eq true ht, Kernel.const_apply,
      Measure.dirac_apply' true (measurableSet_singleton false),
      indicator_of_notMem (by simp)] at hle
    exact le_antisymm hle bot_le
  have htrue : μ ({true} : Set Bool) = 0 := by
    have hle := hμ_le false false {true} (measurableSet_singleton true)
    rw [const_dirac_pow_eq false ht, Kernel.const_apply,
      Measure.dirac_apply' false (measurableSet_singleton true),
      indicator_of_notMem (by simp)] at hle
    exact le_antisymm hle bot_le
  have huniv : μ univ = 0 := by
    rw [show (univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton true), hfalse, htrue, add_zero]
  exact hμ_pos.ne' huniv

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` fails `(a)`
(`IsUniformPointMinorized`). -/
theorem not_isUniformPointMinorized_const_dirac_bool :
    ¬ IsUniformPointMinorized (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) :=
  fun h ↦ not_isUniformPowerMinorized_const_dirac_bool h.to_isUniformPowerMinorized

/-- The policy-dependent Dirac family `K i x = Measure.dirac i` on `Bool` fails `(e)`
(`IsUniformPowerMajorized`). -/
theorem not_isUniformPowerMajorized_const_dirac_bool :
    ¬ IsUniformPowerMajorized (fun i : Bool ↦ Kernel.const Bool (Measure.dirac i)) := by
  intro h
  obtain ⟨t, ht, μ, hμ_lt2, hμ_ge⟩ := isUniformPowerMajorized_iff.mp h
  have hfalse : (1 : ℝ≥0∞) ≤ μ {false} := by
    have hge := hμ_ge false false {false} (measurableSet_singleton false)
    rwa [const_dirac_pow_eq false ht, Kernel.const_apply,
      Measure.dirac_apply_of_mem (mem_singleton false)] at hge
  have htrue : (1 : ℝ≥0∞) ≤ μ {true} := by
    have hge := hμ_ge true true {true} (measurableSet_singleton true)
    rwa [const_dirac_pow_eq true ht, Kernel.const_apply,
      Measure.dirac_apply_of_mem (mem_singleton true)] at hge
  have hge2 : (2 : ℝ≥0∞) ≤ μ univ := by
    rw [show (univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton true)]
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ ≤ μ {false} + μ {true} := add_le_add hfalse htrue
  exact hμ_lt2.not_ge hge2

end DiracBoolSeparation

section ResetMixtureBoolWitness

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(a)` (`IsUniformPointMinorized`).
-/
theorem isUniformPointMinorized_resetMixture_bool :
    IsUniformPointMinorized
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  isUniformPointMinorized_resetMixtureKernel true (by norm_num : (0 : ℝ) < 1 / 2) fun _ ↦ le_rfl

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(b)` (`IsUniformPowerMinorized`).
-/
theorem isUniformPowerMinorized_resetMixture_bool :
    IsUniformPowerMinorized
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  isUniformPointMinorized_resetMixture_bool.to_isUniformPowerMinorized

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(c)`
(`IsUniformBoundedBelowDensity`). -/
theorem isUniformBoundedBelowDensity_resetMixture_bool :
    IsUniformBoundedBelowDensity
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) := by
  let p : Bool → Bool → Bool → ℝ≥0∞ :=
    fun _ x y ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true) x {y}
  refine isUniformBoundedBelowDensity_iff.mpr ⟨Measure.count, inferInstance, p,
    fun _ _ ↦ Measurable.of_discrete, fun i x B hB ↦ ?_, 1 / 2, by norm_num, {true},
    measurableSet_singleton true, by simp, fun i x y hy ↦ ?_⟩
  · rw [← lintegral_indicator hB, lintegral_count]
    exact (Measure.tsum_indicator_apply_singleton _ B hB).symm
  · obtain rfl : y = true := mem_singleton_iff.mp hy
    simp only [p, resetMixtureKernel_apply', Measure.dirac_apply_of_mem (mem_singleton true),
      mul_one]
    exact le_add_self

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(d)`
(`IsUniformMinorizedDensity`). -/
theorem isUniformMinorizedDensity_resetMixture_bool :
    IsUniformMinorizedDensity
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  isUniformBoundedBelowDensity_resetMixture_bool.to_isUniformMinorizedDensity

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(e)`
(`IsUniformPowerMajorized`). -/
theorem isUniformPowerMajorized_resetMixture_bool :
    IsUniformPowerMajorized
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + Measure.dirac true
  have hμ_lt2 : μ univ < 2 := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by norm_num [ENNReal.ofReal_div_of_pos]
    calc μ univ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal 1 := by
          simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
            hhalf, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (3 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num
      _ < ENNReal.ofReal 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      _ = 2 := by norm_num
  refine isUniformPowerMajorized_iff.mpr ⟨1, le_rfl, μ, hμ_lt2, fun _ x B _ ↦ ?_⟩
  rw [pow_one, resetMixtureKernel_apply']
  have hhalf : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have hhalf' : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hhalf, hhalf']
  cases x <;> simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  · calc (1 / 2 : ℝ≥0∞) * Measure.dirac false B + (1 / 2 : ℝ≥0∞) * Measure.dirac true B
        ≤ (1 / 2 : ℝ≥0∞) * Measure.dirac false B + 1 * Measure.dirac true B := by
          gcongr; norm_num
      _ = (1 / 2 : ℝ≥0∞) * Measure.dirac false B + Measure.dirac true B := by rw [one_mul]
  · rw [← add_mul, show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by simpa using ENNReal.inv_two_add_inv_two,
      one_mul]
    exact le_add_self

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(f)`
(`IsUniformPowerDobrushinLtOne`). -/
theorem isUniformPowerDobrushinLtOne_resetMixture_bool :
    IsUniformPowerDobrushinLtOne
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  @IsUniformPowerMinorized.to_isUniformPowerDobrushinLtOne Bool Bool _ _
    (fun _ ↦ isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _)
    isUniformPowerMinorized_resetMixture_bool

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(g)`
(`IsUniformPolicyPowerMinorized`). -/
theorem isUniformPolicyPowerMinorized_resetMixture_bool :
    IsUniformPolicyPowerMinorized
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  isUniformPowerMinorized_resetMixture_bool.to_isUniformPolicyPowerMinorized

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(h)`
(`IsUniformGeomErgodic`). -/
theorem isUniformGeomErgodic_resetMixture_bool :
    IsUniformGeomErgodic
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  @IsUniformPowerDobrushinLtOne.to_isUniformGeomErgodic Bool Bool _ inferInstance _
    (fun _ ↦ isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _)
    isUniformPowerDobrushinLtOne_resetMixture_bool

/-- The `resetMixtureKernel` family on `Bool` satisfies condition `(i)` (`IsUniformErgodic`). -/
theorem isUniformErgodic_resetMixture_bool :
    IsUniformErgodic
      (fun _ : Bool ↦ resetMixtureKernel (1 / 2 : ℝ) (Measure.dirac true)) :=
  isUniformGeomErgodic_resetMixture_bool.to_isUniformErgodic

end ResetMixtureBoolWitness

end UniformErgodicityWitnesses

end ProbabilityTheory
