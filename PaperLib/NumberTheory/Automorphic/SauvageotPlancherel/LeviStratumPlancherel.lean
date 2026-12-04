module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UrysohnsLemma

import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

/-!
# Levi-Stratum Plancherel Decompositions, Clopen Packet Isolation, and Multiplicity Extraction

This module extends Sauvageot's Plancherel density calculus (`PlancherelDensity`) to multi-stratum
Plancherel measures `μ = ∑_i μ_i` (`Measure.sum`, finite sums, binary sums, scalar multiples),
clopen decompositions `Θ = Θ_disc ⊔ Θ_cont` of the tempered dual, and formal-degree multiplicity
extraction on discrete packets `μ_disc = ∑_{π ∈ F} m(π) d(π) δ_π` (Sauvageot 1997, §§4–7;
Arthur 1989, §§3–6; Shin 2012, §§3–4) under standard Lean axioms.

1. **Multi-stratum continuity sets (`isContinuitySet_sum_iff`, `isContinuitySet_finset_sum_iff`,
   `isContinuitySet_add_iff`, `isContinuitySet_smul_iff`)**: downward monotonicity under `μ ≤ ν` and
   boundary-nullity equivalence across every Levi stratum `μ_fam i`.
2. **Downward transfer (`AdmissibleSandwich.toStratum`, `IsSandwichDense.of_sum`)**: stratum gap
   bounds `(s.toStratum i).gap ≤ s.gap`, `∑' i, (s.toStratum i).gap = s.gap`, finite-sum bounds,
   downward `IsSandwichDense`, and multi-stratum Urysohn bumps.
3. **Clopen isolation (`frontier_inter_clopen`, `isContinuitySet_clopen_partition_iff`,
   `indicator_inter_eq_indicator_clopen`, `compactOpenIndicatorMap`)**: frontier localization,
   indicator factorization, and regularity-free `C_c(Θ, ℝ)` sandwiching of compact-open packets.
4. **Formal-degree packet isolation (`discretePacketMeasure`,
   `sauvageot_discretePacket_clopen_trace_isolation`,
   `sauvageot_isolated_atom_multiplicity_extraction`,
   `sauvageot_mixed_plancherel_window_isolation`)**: trace isolation of
   `∑_{π ∈ F} m(π) d(π) w(π)` and `m(π₀)`, plus concrete ground witnesses and sharpness.

## Main definitions

* `SauvageotPlancherel.AdmissibleSandwich.monoMeasure`, `toStratum`, `toFinsetStratum`,
  `compactOpenIndicatorMap`, `discretePacketMeasure`.

## Main results

* `SauvageotPlancherel.isContinuitySet_sum_iff`, `AdmissibleSandwich.tsum_gap_toStratum_eq`,
  `IsSandwichDense.of_sum`, `frontier_inter_clopen`,
  `sauvageot_discretePacket_clopen_trace_isolation`,
  `sauvageot_isolated_atom_multiplicity_extraction`, `sauvageot_mixed_plancherel_window_isolation`.

## References

* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Sections 4–7, doi:10.1023/A:1000216412619.
* J. Arthur, *The $L^2$-Lefschetz numbers of Hecke operators*, Inventiones Mathematicae 97 (1989),
  no. 2, 257–290, Sections 3–6, doi:10.1007/BF01389042.
* S. W. Shin, *Automorphic Plancherel density theorem*, Israel Journal of Mathematics 192 (2012),
  no. 1, 83–120, Sections 3–4, doi:10.1007/s11856-012-0018-z.

## Tags

Plancherel density, Levi stratum, Sauvageot principle, clopen Bernstein component, discrete series,
formal degree, automorphic multiplicity
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Continuity-Set Calculus Across Measure Dominance, Sums, and Levi Strata -/

section FinsetMeasureHelpers

private lemma finset_sum_measure_apply {ι Θ : Type*} [MeasurableSpace Θ]
    (F : Finset ι) (μ_fam : ι → Measure Θ) (S : Set Θ) :
    (∑ i ∈ F, μ_fam i) S = ∑ i ∈ F, μ_fam i S := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply]
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma le_finset_sum_measure {ι Θ : Type*} [MeasurableSpace Θ]
    {F : Finset ι} {μ_fam : ι → Measure Θ} {i : ι} (hi : i ∈ F) :
    μ_fam i ≤ ∑ j ∈ F, μ_fam j := fun S ↦ by
  rw [finset_sum_measure_apply]
  exact Finset.single_le_sum (fun j _ ↦ (zero_le : 0 ≤ μ_fam j S)) hi

end FinsetMeasureHelpers

section MultiStratumContinuitySets

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]

/-- Downward measure monotonicity of continuity sets under `μ ≤ ν`. -/
theorem IsContinuitySet.mono_measure {μ ν : Measure Θ} {Ω : Set Θ}
    (hΩ : IsContinuitySet ν Ω) (hle : μ ≤ ν) : IsContinuitySet μ Ω := by
  rw [isContinuitySet_iff] at hΩ ⊢
  exact le_antisymm ((hle (frontier Ω)).trans_eq hΩ) (zero_le : 0 ≤ μ (frontier Ω))

/-- Every subset `Ω ⊆ Θ` is a continuity set for `0 : Measure Θ`. -/
@[simp]
theorem isContinuitySet_zero (Ω : Set Θ) : IsContinuitySet (0 : Measure Θ) Ω := by
  rw [isContinuitySet_iff, FunLike.coe_zero, Pi.zero_apply]

/-- Binary sum characterization: `IsContinuitySet (μ₁ + μ₂) Ω` iff both summands vanish on `∂Ω`. -/
theorem isContinuitySet_add_iff {μ₁ μ₂ : Measure Θ} {Ω : Set Θ} :
    IsContinuitySet (μ₁ + μ₂) Ω ↔ IsContinuitySet μ₁ Ω ∧ IsContinuitySet μ₂ Ω := by
  rw [isContinuitySet_iff, isContinuitySet_iff, isContinuitySet_iff, add_apply, add_eq_zero]

/-- Closure of continuity sets under binary addition of measures. -/
theorem IsContinuitySet.add_measure {μ₁ μ₂ : Measure Θ} {Ω : Set Θ}
    (h₁ : IsContinuitySet μ₁ Ω) (h₂ : IsContinuitySet μ₂ Ω) :
    IsContinuitySet (μ₁ + μ₂) Ω :=
  isContinuitySet_add_iff.mpr ⟨h₁, h₂⟩

/-- Scaling a measure by any `c : ℝ≥0∞` preserves continuity sets. -/
theorem IsContinuitySet.smul_measure {μ : Measure Θ} {Ω : Set Θ}
    (c : ℝ≥0∞) (hΩ : IsContinuitySet μ Ω) : IsContinuitySet (c • μ) Ω := by
  rw [isContinuitySet_iff] at hΩ ⊢
  rw [smul_apply, smul_eq_mul, hΩ, mul_zero]

/-- For `c ≠ 0` in `ℝ≥0∞`, `Ω` is a `(c • μ)`-continuity set iff `Ω` is a `μ`-continuity set. -/
theorem isContinuitySet_smul_iff {c : ℝ≥0∞} (hc₀ : c ≠ 0) {μ : Measure Θ} {Ω : Set Θ} :
    IsContinuitySet (c • μ) Ω ↔ IsContinuitySet μ Ω := by
  refine ⟨fun h ↦ ?_, IsContinuitySet.smul_measure c⟩
  rw [isContinuitySet_iff, smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact isContinuitySet_iff.mpr (h.resolve_left hc₀)

/-- Scaling a measure by `ENNReal.ofReal c` (`c : ℝ`) preserves continuity sets. -/
theorem IsContinuitySet.ofReal_smul {μ : Measure Θ} {Ω : Set Θ}
    (c : ℝ) (hΩ : IsContinuitySet μ Ω) : IsContinuitySet (ENNReal.ofReal c • μ) Ω :=
  hΩ.smul_measure (ENNReal.ofReal c)

/-- For `0 < c`, `Ω` is an `(ENNReal.ofReal c • μ)`-continuity set iff `IsContinuitySet μ Ω`. -/
theorem isContinuitySet_ofReal_smul_iff {c : ℝ} (hc : 0 < c) {μ : Measure Θ} {Ω : Set Θ} :
    IsContinuitySet (ENNReal.ofReal c • μ) Ω ↔ IsContinuitySet μ Ω :=
  isContinuitySet_smul_iff (ENNReal.ofReal_pos.mpr hc).ne'

/-- Finite Levi-stratum sum characterization of `IsContinuitySet (∑ i ∈ F, μ_fam i) Ω`. -/
theorem isContinuitySet_finset_sum_iff {ι : Type*} (F : Finset ι)
    {μ_fam : ι → Measure Θ} {Ω : Set Θ} :
    IsContinuitySet (∑ i ∈ F, μ_fam i) Ω ↔ ∀ i ∈ F, IsContinuitySet (μ_fam i) Ω := by
  simp only [isContinuitySet_iff, finset_sum_measure_apply, Finset.sum_eq_zero_iff]

/-- Countable Levi-stratum sum characterization of `IsContinuitySet (Measure.sum μ_fam) Ω`
without topological measurability hypotheses on `Θ`. -/
theorem isContinuitySet_sum_countable_iff {ι : Type*} [Countable ι]
    {μ_fam : ι → Measure Θ} {Ω : Set Θ} :
    IsContinuitySet (Measure.sum μ_fam) Ω ↔ ∀ i : ι, IsContinuitySet (μ_fam i) Ω := by
  simp only [isContinuitySet_iff, Measure.sum_apply_of_countable, tsum_eq_zero_iff]

/-- General Levi-stratum Plancherel sum characterization on `[OpensMeasurableSpace Θ]` for an
arbitrary index type `ι`. -/
theorem isContinuitySet_sum_iff {ι : Type*} [OpensMeasurableSpace Θ]
    {μ_fam : ι → Measure Θ} {Ω : Set Θ} :
    IsContinuitySet (Measure.sum μ_fam) Ω ↔ ∀ i : ι, IsContinuitySet (μ_fam i) Ω := by
  simp only [isContinuitySet_iff, Measure.sum_apply μ_fam measurableSet_frontier, tsum_eq_zero_iff]

end MultiStratumContinuitySets

/-! ### 2. Downward Sandwich & Density Transfer and Multi-Stratum Urysohn Approximation -/

section LeviStratumSandwiches

namespace AdmissibleSandwich

variable {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]
variable {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {g : Θ → ℝ}

private lemma gap_eq_integral_sub {μ : Measure Θ} (s : AdmissibleSandwich transform μ g) :
    s.gap = ∫ θ, (transform s.upper θ - transform s.lower θ) ∂μ :=
  s.gap_eq_sub.trans (integral_sub s.integrable_upper s.integrable_lower).symm

/-- Restriction of an admissible sandwich `s` along `μ ≤ ν`, preserving `(s.lower, s.upper)`. -/
@[expose, simps]
def monoMeasure {μ ν : Measure Θ} (s : AdmissibleSandwich transform ν g) (hle : μ ≤ ν) :
    AdmissibleSandwich transform μ g where
  lower := s.lower
  upper := s.upper
  lower_le := s.lower_le
  le_upper := s.le_upper
  integrable_lower := s.integrable_lower.mono_measure hle
  integrable_upper := s.integrable_upper.mono_measure hle

/-- Monotonicity of the `L¹` sandwich gap under `μ ≤ ν`: `(s.monoMeasure hle).gap ≤ s.gap`. -/
theorem gap_monoMeasure_le {μ ν : Measure Θ} (s : AdmissibleSandwich transform ν g)
    (hle : μ ≤ ν) : (s.monoMeasure hle).gap ≤ s.gap := by
  rw [gap_eq_integral_sub, gap_eq_integral_sub, monoMeasure_upper, monoMeasure_lower]
  exact integral_mono_measure hle (Eventually.of_forall s.transform_sub_nonneg) s.integrable_sub

/-- Projection of an admissible sandwich on `μ₁ + μ₂` to `μ₁`. -/
@[expose, simps!]
def toAddLeft {μ₁ μ₂ : Measure Θ} (s : AdmissibleSandwich transform (μ₁ + μ₂) g) :
    AdmissibleSandwich transform μ₁ g :=
  s.monoMeasure (Measure.le_add_right le_rfl)

/-- Projection of an admissible sandwich on `μ₁ + μ₂` to `μ₂`. -/
@[expose, simps!]
def toAddRight {μ₁ μ₂ : Measure Θ} (s : AdmissibleSandwich transform (μ₁ + μ₂) g) :
    AdmissibleSandwich transform μ₂ g :=
  s.monoMeasure (Measure.le_add_left le_rfl)

/-- Exact gap additivity across binary sums: `s.gap = s.toAddLeft.gap + s.toAddRight.gap`. -/
theorem gap_eq_add_of_add_measure {μ₁ μ₂ : Measure Θ}
    (s : AdmissibleSandwich transform (μ₁ + μ₂) g) :
    s.gap = s.toAddLeft.gap + s.toAddRight.gap := by
  rw [gap_eq_integral_sub, gap_eq_integral_sub, gap_eq_integral_sub]
  exact integral_add_measure s.toAddLeft.integrable_sub s.toAddRight.integrable_sub

/-- Pushforward of an admissible sandwich on `μ` to `c • μ` (`c ≠ ⊤`). -/
@[expose, simps]
def toSmulMeasure {μ : Measure Θ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (s : AdmissibleSandwich transform μ g) :
    AdmissibleSandwich transform (c • μ) g where
  lower := s.lower
  upper := s.upper
  lower_le := s.lower_le
  le_upper := s.le_upper
  integrable_lower := s.integrable_lower.smul_measure hc
  integrable_upper := s.integrable_upper.smul_measure hc

/-- Scaling `μ` by `c ≠ ⊤` multiplies `s.gap` by `c.toReal`. -/
theorem gap_toSmulMeasure {μ : Measure Θ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (s : AdmissibleSandwich transform μ g) :
    (s.toSmulMeasure c hc).gap = c.toReal * s.gap := by
  rw [gap_eq_integral_sub, gap_eq_integral_sub, toSmulMeasure_upper, toSmulMeasure_lower,
    integral_smul_measure, smul_eq_mul]

/-- Descent of an admissible sandwich from `c • μ` back to `μ` (`c ≠ 0`, `c ≠ ⊤`). -/
@[expose, simps]
def ofSmulMeasure {μ : Measure Θ} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ⊤)
    (s : AdmissibleSandwich transform (c • μ) g) :
    AdmissibleSandwich transform μ g where
  lower := s.lower
  upper := s.upper
  lower_le := s.lower_le
  le_upper := s.le_upper
  integrable_lower := (integrable_smul_measure hc₀ hc).mp s.integrable_lower
  integrable_upper := (integrable_smul_measure hc₀ hc).mp s.integrable_upper

/-- Descending from `c • μ` (`c ≠ 0`, `c ≠ ⊤`) multiplies `s.gap` by `(c.toReal)⁻¹`. -/
theorem gap_ofSmulMeasure {μ : Measure Θ} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ⊤)
    (s : AdmissibleSandwich transform (c • μ) g) :
    (s.ofSmulMeasure hc₀ hc).gap = c.toReal⁻¹ * s.gap := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc₀ hc
  have hmul : s.gap = c.toReal * (s.ofSmulMeasure hc₀ hc).gap := by
    rw [gap_eq_integral_sub, gap_eq_integral_sub, ofSmulMeasure_upper, ofSmulMeasure_lower,
      integral_smul_measure, smul_eq_mul]
  rw [hmul, inv_mul_cancel_left₀ hc_pos.ne']

/-- Pushforward of an admissible sandwich on `μ` to `ENNReal.ofReal c • μ`. -/
@[expose, simps!]
def toOfRealSmul {μ : Measure Θ} (c : ℝ) (s : AdmissibleSandwich transform μ g) :
    AdmissibleSandwich transform (ENNReal.ofReal c • μ) g :=
  s.toSmulMeasure (ENNReal.ofReal c) ENNReal.ofReal_ne_top

/-- For `0 ≤ c`, scaling `μ` by `ENNReal.ofReal c` scales `s.gap` by `c`. -/
theorem gap_toOfRealSmul {μ : Measure Θ} {c : ℝ} (hc : 0 ≤ c)
    (s : AdmissibleSandwich transform μ g) :
    (s.toOfRealSmul c).gap = c * s.gap := by
  rw [toOfRealSmul, gap_toSmulMeasure, ENNReal.toReal_ofReal hc]

/-- **Per-Stratum Sandwich Projection**: restricts `s` on `Measure.sum μ_fam` to `μ_fam i`. -/
@[expose, simps!]
noncomputable def toStratum {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) (i : ι) :
    AdmissibleSandwich transform (μ_fam i) g :=
  s.monoMeasure (Measure.le_sum μ_fam i)

/-- Per-stratum sandwich gap bound `(s.toStratum i).gap ≤ s.gap`. -/
theorem gap_toStratum_le {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) (i : ι) :
    (s.toStratum i).gap ≤ s.gap :=
  s.gap_monoMeasure_le (Measure.le_sum μ_fam i)

/-- Exact `HasSum` decomposition of `s.gap` across all Levi strata `i : ι`. -/
theorem hasSum_gap_toStratum {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) :
    HasSum (fun i : ι ↦ (s.toStratum i).gap) s.gap := by
  have hfun : (fun i : ι ↦ (s.toStratum i).gap) =
      fun i : ι ↦ ∫ θ, (transform s.upper θ - transform s.lower θ) ∂(μ_fam i) :=
    funext fun i ↦ gap_eq_integral_sub (s.toStratum i)
  rw [hfun, gap_eq_integral_sub s]
  exact hasSum_integral_measure s.integrable_sub

/-- Summability of the per-stratum sandwich gaps `i ↦ (s.toStratum i).gap`. -/
theorem summable_gap_toStratum {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) :
    Summable (fun i : ι ↦ (s.toStratum i).gap) :=
  s.hasSum_gap_toStratum.summable

/-- Exact unconditional `tsum` identity `∑' i, (s.toStratum i).gap = s.gap`. -/
theorem tsum_gap_toStratum_eq {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) :
    (∑' i : ι, (s.toStratum i).gap) = s.gap :=
  s.hasSum_gap_toStratum.tsum_eq

/-- Infinite-series Levi-stratum gap bound `∑' i, (s.toStratum i).gap ≤ s.gap`. -/
theorem tsum_gap_toStratum_le {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) :
    (∑' i : ι, (s.toStratum i).gap) ≤ s.gap :=
  s.tsum_gap_toStratum_eq.le

/-- Finite-subfamily Levi-stratum gap bound `∑ i ∈ F, (s.toStratum i).gap ≤ s.gap`. -/
theorem sum_gap_toStratum_le {ι : Type*} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (Measure.sum μ_fam) g) (F : Finset ι) :
    (∑ i ∈ F, (s.toStratum i).gap) ≤ s.gap :=
  (s.summable_gap_toStratum.sum_le_tsum F (fun i _ ↦ (s.toStratum i).gap_nonneg)).trans_eq
    s.tsum_gap_toStratum_eq

/-- Projection of an admissible sandwich on `∑ j ∈ F, μ_fam j` to `μ_fam i` (`i ∈ F`). -/
noncomputable def toFinsetStratum {ι : Type*} {F : Finset ι} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (∑ j ∈ F, μ_fam j) g) {i : ι} (hi : i ∈ F) :
    AdmissibleSandwich transform (μ_fam i) g :=
  s.monoMeasure (le_finset_sum_measure hi)

/-- Per-stratum gap bound `(s.toFinsetStratum hi).gap ≤ s.gap` on a finite sum of strata. -/
theorem gap_toFinsetStratum_le {ι : Type*} {F : Finset ι} {μ_fam : ι → Measure Θ}
    (s : AdmissibleSandwich transform (∑ j ∈ F, μ_fam j) g) {i : ι} (hi : i ∈ F) :
    (s.toFinsetStratum hi).gap ≤ s.gap :=
  s.gap_monoMeasure_le (le_finset_sum_measure hi)

end AdmissibleSandwich

section DensityTransfer

variable {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [MeasurableSpace Θ]
variable {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}

/-- Downward measure monotonicity of `IsSandwichDense` along `μ ≤ ν`. -/
theorem IsSandwichDense.mono_measure {μ ν : Measure Θ}
    (hdense : IsSandwichDense transform ν) (hle : μ ≤ ν) :
    IsSandwichDense transform μ := fun φ _ hε ↦ by
  obtain ⟨s, hs⟩ := hdense φ hε
  exact ⟨s.monoMeasure hle, (s.gap_monoMeasure_le hle).trans_lt hs⟩

/-- Left-summand inheritance of `IsSandwichDense` from `μ₁ + μ₂` to `μ₁`. -/
theorem IsSandwichDense.of_add_left {μ₁ μ₂ : Measure Θ}
    (hdense : IsSandwichDense transform (μ₁ + μ₂)) : IsSandwichDense transform μ₁ :=
  hdense.mono_measure (Measure.le_add_right le_rfl)

/-- Right-summand inheritance of `IsSandwichDense` from `μ₁ + μ₂` to `μ₂`. -/
theorem IsSandwichDense.of_add_right {μ₁ μ₂ : Measure Θ}
    (hdense : IsSandwichDense transform (μ₁ + μ₂)) : IsSandwichDense transform μ₂ :=
  hdense.mono_measure (Measure.le_add_left le_rfl)

/-- Scaling invariance of `IsSandwichDense` under `c • μ` (`c ≠ ⊤`). -/
theorem IsSandwichDense.smul_measure {μ : Measure Θ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hdense : IsSandwichDense transform μ) : IsSandwichDense transform (c • μ) := by
  intro φ ε hε
  have hpos : 0 < c.toReal + 1 := by positivity
  obtain ⟨s, hs⟩ := hdense φ (div_pos hε hpos)
  refine ⟨s.toSmulMeasure c hc, ?_⟩
  rw [AdmissibleSandwich.gap_toSmulMeasure]
  calc
    c.toReal * s.gap ≤ (c.toReal + 1) * s.gap :=
      mul_le_mul_of_nonneg_right (by linarith) s.gap_nonneg
    _ < (c.toReal + 1) * (ε / (c.toReal + 1)) := mul_lt_mul_of_pos_left hs hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- Descent of `IsSandwichDense` from `c • μ` to `μ` (`c ≠ 0`, `c ≠ ⊤`). -/
theorem IsSandwichDense.of_smul_measure {μ : Measure Θ} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ⊤)
    (hdense : IsSandwichDense transform (c • μ)) : IsSandwichDense transform μ := by
  intro φ ε hε
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc₀ hc
  obtain ⟨s, hs⟩ := hdense φ (mul_pos hc_pos hε)
  refine ⟨s.ofSmulMeasure hc₀ hc, ?_⟩
  rw [AdmissibleSandwich.gap_ofSmulMeasure]
  exact (mul_lt_mul_of_pos_left hs (inv_pos.mpr hc_pos)).trans_eq
    (inv_mul_cancel_left₀ hc_pos.ne' ε)

/-- Scaling invariance of `IsSandwichDense` under `ENNReal.ofReal c • μ`. -/
theorem IsSandwichDense.ofReal_smul {μ : Measure Θ} (c : ℝ)
    (hdense : IsSandwichDense transform μ) :
    IsSandwichDense transform (ENNReal.ofReal c • μ) :=
  hdense.smul_measure (ENNReal.ofReal c) ENNReal.ofReal_ne_top

/-- **Downward Levi-Stratum Sandwich-Density Theorem**: `IsSandwichDense` on `Measure.sum μ_fam`
transfers downward to every individual Levi stratum `μ_fam i`. -/
theorem IsSandwichDense.of_sum {ι : Type*} {μ_fam : ι → Measure Θ}
    (hdense : IsSandwichDense transform (Measure.sum μ_fam)) (i : ι) :
    IsSandwichDense transform (μ_fam i) :=
  hdense.mono_measure (Measure.le_sum μ_fam i)

/-- Downward transfer of `IsSandwichDense` from `∑ j ∈ F, μ_fam j` to every `i ∈ F`. -/
theorem IsSandwichDense.of_finset_sum {ι : Type*} {F : Finset ι} {μ_fam : ι → Measure Θ}
    (hdense : IsSandwichDense transform (∑ j ∈ F, μ_fam j)) {i : ι} (hi : i ∈ F) :
    IsSandwichDense transform (μ_fam i) :=
  hdense.mono_measure (le_finset_sum_measure hi)

end DensityTransfer

section SimultaneousMultiStratumSandwiches

private lemma integrable_finset_sum_of_forall {ι Θ : Type*} [MeasurableSpace Θ]
    (F : Finset ι) (μ_fam : ι → Measure Θ) {f : Θ → ℝ}
    (hf : ∀ i ∈ F, Integrable f (μ_fam i)) : Integrable f (∑ i ∈ F, μ_fam i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact integrable_zero_measure
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))⟩

private lemma integral_finset_sum_of_forall {ι Θ : Type*} [MeasurableSpace Θ]
    (F : Finset ι) (μ_fam : ι → Measure Θ) {f : Θ → ℝ}
    (hf : ∀ i ∈ F, Integrable f (μ_fam i)) :
    (∫ θ, f θ ∂(∑ i ∈ F, μ_fam i)) = ∑ i ∈ F, ∫ θ, f θ ∂(μ_fam i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero_measure]
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := integrable_finset_sum_of_forall s μ_fam
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, integral_add_measure ha_int hs_int,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private def ccMax {Θ : Type*} [TopologicalSpace Θ]
    (f g : CompactlySupportedContinuousMap Θ ℝ) : CompactlySupportedContinuousMap Θ ℝ :=
  ⟨⟨fun θ ↦ max (f θ) (g θ), f.toContinuousMap.continuous.max g.toContinuousMap.continuous⟩,
    f.hasCompactSupport.sup g.hasCompactSupport⟩

private def ccMin {Θ : Type*} [TopologicalSpace Θ]
    (f g : CompactlySupportedContinuousMap Θ ℝ) : CompactlySupportedContinuousMap Θ ℝ :=
  ⟨⟨fun θ ↦ min (f θ) (g θ), f.toContinuousMap.continuous.min g.toContinuousMap.continuous⟩,
    f.hasCompactSupport.inf g.hasCompactSupport⟩

private lemma cc_sub_integrable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ]
    (u l : CompactlySupportedContinuousMap Θ ℝ) : Integrable (fun θ ↦ u θ - l θ) μ :=
  (u.toContinuousMap.continuous.integrable_of_hasCompactSupport u.hasCompactSupport).sub
    (l.toContinuousMap.continuous.integrable_of_hasCompactSupport l.hasCompactSupport)

private lemma exists_upper_bump_in_compact {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω)) :
    ∃ φ_upp : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ_upp θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
      ∀ θ, Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ := by
  obtain ⟨K', hK', hsub_K'⟩ := exists_compact_superset hΩ_compact
  obtain ⟨g_upp, hg_zero, hg_one, hg_Icc⟩ := exists_continuous_zero_one_of_isCompact
    hΩ_compact isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hsub_K')
  have hsupp : Function.support (fun θ ↦ 1 - g_upp θ) ⊆ K' := fun θ hθ ↦ by
    by_contra hnotK'
    have h1 : g_upp θ = 1 := hg_one fun hint ↦ hnotK' (interior_subset hint)
    exact hθ (by simp only [h1, sub_self])
  refine ⟨⟨⟨fun θ ↦ 1 - g_upp θ, continuous_const.sub g_upp.continuous⟩,
      HasCompactSupport.of_support_subset_isCompact hK' hsupp⟩,
    fun θ ↦ sub_nonneg.mpr (hg_Icc θ).2, fun θ ↦ sub_le_self 1 (hg_Icc θ).1, fun θ ↦ ?_⟩
  by_cases hθ : θ ∈ Ω
  · have h0 : g_upp θ = 0 := hg_zero (subset_closure hθ)
    change Ω.indicator (1 : Θ → ℝ) θ ≤ 1 - g_upp θ
    rw [Set.indicator_of_mem hθ, Pi.one_apply, h0, sub_zero]
  · rw [Set.indicator_of_notMem hθ]; exact sub_nonneg.mpr (hg_Icc θ).2

/-- **Simultaneous Multi-Stratum Urysohn Bump Theorem**: given a finite family `F : Finset ι` of
outer-regular, compact-inner-regular Radon measures `μ_fam i` on a locally compact Hausdorff Borel
space `Θ` and a relatively compact `(∑ i ∈ F, μ_fam i)`-continuity set `Ω`, there exists a single
`[0, 1]` bump pair `(φ_low, φ_upp) ∈ C_c(Θ, ℝ)` bracketing `Ω.indicator 1` with total gap `< ε`. -/
theorem exists_compactlySupported_sandwich_finset_sum {ι Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (F : Finset ι) (μ_fam : ι → Measure Θ)
    [∀ i, IsFiniteMeasureOnCompacts (μ_fam i)]
    [∀ i, (μ_fam i).OuterRegular] [∀ i, (μ_fam i).InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet (∑ i ∈ F, μ_fam i) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ_low φ_upp : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ_low θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
      (∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ) ∧
      ∫ θ, (φ_upp θ - φ_low θ) ∂(∑ i ∈ F, μ_fam i) < ε := by
  classical
  have hcont_all := (isContinuitySet_finset_sum_iff F).mp hΩ_cont
  set N : ℝ := (F.card : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hεN : 0 < ε / N := div_pos hε hN_pos
  suffices ∀ S : Finset ι, (∀ i ∈ S, IsContinuitySet (μ_fam i) Ω) →
      ∃ φ_low φ_upp : CompactlySupportedContinuousMap Θ ℝ,
        (∀ θ, 0 ≤ φ_low θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
        (∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ) ∧
        ∀ i ∈ S, ∫ θ, (φ_upp θ - φ_low θ) ∂(μ_fam i) < ε / N by
    obtain ⟨φ_low, φ_upp, h0, h1, hbr, hper⟩ := this F hcont_all
    refine ⟨φ_low, φ_upp, h0, h1, hbr, ?_⟩
    rw [integral_finset_sum_of_forall F μ_fam fun i _ ↦ cc_sub_integrable (μ_fam i) φ_upp φ_low]
    have hsum_le : (∑ i ∈ F, ∫ θ, (φ_upp θ - φ_low θ) ∂(μ_fam i)) ≤ ∑ _i ∈ F, (ε / N) :=
      Finset.sum_le_sum fun i hi ↦ (hper i hi).le
    calc
      (∑ i ∈ F, ∫ θ, (φ_upp θ - φ_low θ) ∂(μ_fam i))
        ≤ (F.card : ℝ) * (ε / N) := by simpa only [Finset.sum_const, nsmul_eq_mul] using hsum_le
      _ < N * (ε / N) := mul_lt_mul_of_pos_right (by simp only [N]; linarith) hεN
      _ = ε := mul_div_cancel₀ ε hN_pos.ne'
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨φ_upp, _, hu1, hbr_u⟩ := exists_upper_bump_in_compact hΩ_compact
    refine ⟨0, φ_upp, fun _ ↦ le_refl 0, hu1, fun θ ↦ ⟨?_, hbr_u θ⟩,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    by_cases hθ : θ ∈ Ω <;> simp [CompactlySupportedContinuousMap.coe_zero, hθ, zero_le_one]
  | @insert a T ha ih =>
    intro hS_cont
    obtain ⟨l₁, u₁, hl₁_0, hu₁_1, hbr₁, hgap₁⟩ :=
      exists_compactlySupported_sandwich_indicator_one (μ_fam a) hΩ_compact
        (hS_cont a (Finset.mem_insert_self a T)) hεN
    obtain ⟨l₂, u₂, _, _, hbr₂, hgap₂⟩ :=
      ih (fun i hi ↦ hS_cont i (Finset.mem_insert_of_mem hi))
    refine ⟨ccMax l₁ l₂, ccMin u₁ u₂,
      fun θ ↦ (hl₁_0 θ).trans (le_max_left (l₁ θ) (l₂ θ)),
      fun θ ↦ (min_le_left (u₁ θ) (u₂ θ)).trans (hu₁_1 θ),
      fun θ ↦ ⟨max_le (hbr₁ θ).1 (hbr₂ θ).1, le_min (hbr₁ θ).2 (hbr₂ θ).2⟩, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiT
    · exact (integral_mono (cc_sub_integrable (μ_fam i) (ccMin u₁ u₂) (ccMax l₁ l₂))
        (cc_sub_integrable (μ_fam i) u₁ l₁) fun θ ↦
        sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans_lt hgap₁
    · exact (integral_mono (cc_sub_integrable (μ_fam i) (ccMin u₁ u₂) (ccMax l₁ l₂))
        (cc_sub_integrable (μ_fam i) u₂ l₂) fun θ ↦
        sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans_lt (hgap₂ i hiT)

end SimultaneousMultiStratumSandwiches

end LeviStratumSandwiches

/-! ### 3. Clopen Cuspidal / Bernstein Component Isolation and Indicator Factorization -/

section ClopenIndicatorFactorization

/-- Pointwise factorization `(Ω ∩ Θ_disc).indicator w = Ω.indicator (Θ_disc.indicator w)`. -/
theorem indicator_inter_eq_indicator_clopen {Θ : Type*} (Ω Θ_disc : Set Θ) (w : Θ → ℝ) :
    (Ω ∩ Θ_disc).indicator w = Ω.indicator (Θ_disc.indicator w) := by
  ext θ
  by_cases hΩ : θ ∈ Ω <;> by_cases hD : θ ∈ Θ_disc <;> simp [Set.mem_inter_iff, hΩ, hD]

/-- Pointwise additive split of `Ω.indicator w` across disjoint `Θ = Θ_disc ∪ Θ_cont`. -/
theorem indicator_eq_add_of_disjoint_univ {Θ : Type*} {Θ_disc Θ_cont : Set Θ}
    (hdisj : Disjoint Θ_disc Θ_cont) (hcov : Θ_disc ∪ Θ_cont = Set.univ)
    (Ω : Set Θ) (w : Θ → ℝ) :
    Ω.indicator w = (Ω ∩ Θ_disc).indicator w + (Ω ∩ Θ_cont).indicator w := by
  ext θ
  rcases Set.eq_univ_iff_forall.mp hcov θ with hD | hC
  · have hnotC : θ ∉ Θ_cont := Set.disjoint_left.mp hdisj hD
    by_cases hΩ : θ ∈ Ω <;> simp [Set.mem_inter_iff, hΩ, hD, hnotC]
  · have hnotD : θ ∉ Θ_disc := Set.disjoint_right.mp hdisj hC
    by_cases hΩ : θ ∈ Ω <;> simp [Set.mem_inter_iff, hΩ, hC, hnotD]

end ClopenIndicatorFactorization

section ClopenComponentIsolation

variable {Θ : Type*} [TopologicalSpace Θ]

/-- In a disjoint decomposition `Θ = Θ_disc ∪ Θ_cont` where `Θ_disc` is clopen, `Θ_cont = Θ_discᶜ`
and `Θ_cont` is itself clopen. -/
theorem eq_compl_and_isClopen_of_disjoint_univ {Θ_disc Θ_cont : Set Θ}
    (hdisj : Disjoint Θ_disc Θ_cont) (hcov : Θ_disc ∪ Θ_cont = Set.univ)
    (hdisc : IsClopen Θ_disc) : Θ_cont = Θ_discᶜ ∧ IsClopen Θ_cont := by
  have heq : Θ_cont = Θ_discᶜ := Set.ext fun θ ↦
    ⟨fun hcont hmem ↦ Set.disjoint_left.mp hdisj hmem hcont, fun hnot ↦
      (Set.eq_univ_iff_forall.mp hcov θ).resolve_left hnot⟩
  exact ⟨heq, heq ▸ hdisc.compl⟩

/-- **Unconditional Continuity-Set Property of Clopen Spectral Splits**: for any disjoint clopen
split `Θ = Θ_disc ∪ Θ_cont`, `frontier Θ_disc = ∅` and both components are `μ`-continuity sets. -/
theorem isContinuitySet_of_clopen_partition [MeasurableSpace Θ] (μ : Measure Θ)
    {Θ_disc Θ_cont : Set Θ} (hdisj : Disjoint Θ_disc Θ_cont)
    (hcov : Θ_disc ∪ Θ_cont = Set.univ) (hdisc : IsClopen Θ_disc) :
    frontier Θ_disc = ∅ ∧ IsContinuitySet μ Θ_disc ∧ IsContinuitySet μ Θ_cont :=
  ⟨hdisc.frontier_eq, isContinuitySet_of_isClopen μ hdisc,
    isContinuitySet_of_isClopen μ (eq_compl_and_isClopen_of_disjoint_univ hdisj hcov hdisc).2⟩

/-- Exact closure commutation with clopen intersection: `closure (Ω ∩ C) = closure Ω ∩ C`. -/
theorem closure_inter_clopen (Ω : Set Θ) {C : Set Θ} (hC : IsClopen C) :
    closure (Ω ∩ C) = closure Ω ∩ C := by
  refine Set.Subset.antisymm (Set.subset_inter (closure_mono Set.inter_subset_left)
    ((closure_mono Set.inter_subset_right).trans_eq hC.isClosed.closure_eq)) fun θ ⟨hcl, hθC⟩ ↦ ?_
  rw [mem_closure_iff] at hcl ⊢
  intro U hU hθU
  obtain ⟨y, hyUC, hyΩ⟩ := hcl (U ∩ C) (hU.inter hC.isOpen) ⟨hθU, hθC⟩
  exact ⟨y, hyUC.1, hyΩ, hyUC.2⟩

/-- **Exact Clopen Frontier Factorization**: `frontier (Ω ∩ C) = frontier Ω ∩ C` for clopen `C`. -/
theorem frontier_inter_clopen (Ω : Set Θ) {C : Set Θ} (hC : IsClopen C) :
    frontier (Ω ∩ C) = frontier Ω ∩ C := by
  rw [frontier, frontier, closure_inter_clopen Ω hC, interior_inter, hC.isOpen.interior_eq]
  ext θ; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto

/-- **Clopen Continuity-Set Decomposition Equivalence**: across `Θ = Θ_disc ∪ Θ_cont`, `Ω` is a
`μ`-continuity set iff both `Ω ∩ Θ_disc` and `Ω ∩ Θ_cont` are `μ`-continuity sets. -/
theorem isContinuitySet_clopen_partition_iff [MeasurableSpace Θ] {μ : Measure Θ}
    {Θ_disc Θ_cont : Set Θ} (hdisj : Disjoint Θ_disc Θ_cont)
    (hcov : Θ_disc ∪ Θ_cont = Set.univ) (hdisc : IsClopen Θ_disc) {Ω : Set Θ} :
    IsContinuitySet μ Ω ↔
      IsContinuitySet μ (Ω ∩ Θ_disc) ∧ IsContinuitySet μ (Ω ∩ Θ_cont) := by
  refine ⟨fun hΩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have ⟨_, hcont_cl⟩ := eq_compl_and_isClopen_of_disjoint_univ hdisj hcov hdisc
    exact ⟨hΩ.inter (isContinuitySet_of_isClopen μ hdisc),
      hΩ.inter (isContinuitySet_of_isClopen μ hcont_cl)⟩
  · have hunion : Ω = (Ω ∩ Θ_disc) ∪ (Ω ∩ Θ_cont) := by
      rw [← Set.inter_union_distrib_left, hcov, Set.inter_univ]
    exact hunion ▸ h₁.union h₂

/-- Canonical lift `K.indicator w ∈ C_c(Θ, ℝ)` for compact open `K ⊆ Θ` in `[T2Space Θ]`. -/
@[expose, simps]
noncomputable def compactOpenIndicatorMap [T2Space Θ] {K : Set Θ} (hK_compact : IsCompact K)
    (hK_open : IsOpen K) {w : Θ → ℝ} (hw : Continuous w) :
    CompactlySupportedContinuousMap Θ ℝ where
  toFun := K.indicator w
  continuous_toFun := IsClopen.continuous_indicator ⟨hK_compact.isClosed, hK_open⟩ hw
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact hK_compact Set.support_indicator_subset

/-- **Regularity-Free Compact-Open Packet Sandwich Theorem**: in `[T2Space Θ]`, if `transform` is
`L¹(μ)`-sandwich-dense (with NO regularity hypothesis on `μ`), then `K.indicator w` admits `ε`-tight
admissible sandwiches for every compact open `K ⊆ Θ` and continuous `w : Θ → ℝ`. -/
theorem IsSandwichDense.exists_admissibleSandwich_compact_isOpen {𝒜 : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [T2Space Θ] [MeasurableSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    (hdense : IsSandwichDense transform μ) {K : Set Θ}
    (hK_compact : IsCompact K) (hK_open : IsOpen K) {w : Θ → ℝ} (hw : Continuous w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ (K.indicator w), s.gap < ε :=
  hdense (compactOpenIndicatorMap hK_compact hK_open hw) hε

/-- **Clopen-Cut Continuity-Set Sandwich Theorem**: for any relatively compact `μ`-continuity set
`Ω`, clopen `Θ_disc`, and continuous `w`, `(Ω ∩ Θ_disc).indicator w` admits `ε`-tight admissible
sandwiches. -/
theorem IsSandwichDense.exists_admissibleSandwich_inter_clopen {𝒜 : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ) {Ω Θ_disc : Set Θ}
    (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ Ω)
    (hdisc : IsClopen Θ_disc) {w : Θ → ℝ} (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ ((Ω ∩ Θ_disc).indicator w), s.gap < ε := by
  rw [indicator_inter_eq_indicator_clopen]
  exact hdense.exists_admissibleSandwich_indicator_continuous hΩ_compact hΩ_cont
    (hdisc.continuous_indicator hw) hε

end ClopenComponentIsolation

/-! ### 4. Formal-Degree Multiplicity Measures and Sauvageot Discrete-Packet Trace Isolation -/

section DiscretePacketMultiplicityIsolation

/-- **Formal-Degree Automorphic Discrete-Packet Plancherel Measure**
`μ_disc = ∑_{π ∈ F} m(π) d(π) δ_π`. -/
noncomputable def discretePacketMeasure {Θ : Type*} [MeasurableSpace Θ]
    (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) : Measure Θ :=
  ∑ π ∈ F, ((mult π : ℝ≥0∞) * (formalDeg π : ℝ≥0∞)) • Measure.dirac π

/-- The empty packet carries the zero measure. -/
@[simp]
theorem discretePacketMeasure_empty {Θ : Type*} [MeasurableSpace Θ]
    (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) :
    discretePacketMeasure (∅ : Finset Θ) mult formalDeg = 0 :=
  Finset.sum_empty

/-- Evaluation of `discretePacketMeasure F mult formalDeg` on any measurable subset `S ⊆ Θ`. -/
theorem discretePacketMeasure_apply {Θ : Type*} [MeasurableSpace Θ]
    (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) {S : Set Θ} (hS : MeasurableSet S) :
    discretePacketMeasure F mult formalDeg S =
      ∑ π ∈ F, S.indicator (fun π ↦ (mult π : ℝ≥0∞) * (formalDeg π : ℝ≥0∞)) π := by
  classical
  unfold discretePacketMeasure
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha,
      smul_apply, Measure.dirac_apply' a hS, smul_eq_mul]
    congr 1
    by_cases haS : a ∈ S <;> simp [haS]

/-- Real-valued measure evaluation `(discretePacketMeasure F mult formalDeg).real S` on a
measurable subset `S ⊆ Θ`. -/
theorem discretePacketMeasure_real_apply {Θ : Type*} [MeasurableSpace Θ]
    (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) {S : Set Θ} (hS : MeasurableSet S) :
    (discretePacketMeasure F mult formalDeg).real S =
      ∑ π ∈ F, S.indicator (fun π ↦ (mult π : ℝ) * (formalDeg π : ℝ)) π := by
  rw [Measure.real, discretePacketMeasure_apply F mult formalDeg hS]
  have hne_top : ∀ π ∈ F,
      S.indicator (fun π ↦ (mult π : ℝ≥0∞) * (formalDeg π : ℝ≥0∞)) π ≠ ⊤ := fun π _ ↦ by
    by_cases hπ : π ∈ S
    · rw [Set.indicator_of_mem hπ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (mult π)) ENNReal.coe_ne_top
    · rw [Set.indicator_of_notMem hπ]
      exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum hne_top]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π ∈ S
  · simp only [Set.indicator_of_mem hπ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.coe_toReal]
  · simp only [Set.indicator_of_notMem hπ, ENNReal.toReal_zero]

/-- Every `w : Θ → ℝ` is integrable with respect to `discretePacketMeasure` on
`[MeasurableSingletonClass Θ]`. -/
theorem integrable_discretePacketMeasure {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    (w : Θ → ℝ) : Integrable w (discretePacketMeasure F mult formalDeg) :=
  integrable_finset_sum_of_forall F _ fun π _ ↦
    (integrable_dirac (by simp only [eNorm_lt_top])).smul_measure
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (mult π)) ENNReal.coe_ne_top)

/-- **Exact Bochner Integral Formula for Formal-Degree Discrete Packets**:
`∫ π, w π ∂discretePacketMeasure F mult formalDeg = ∑ π ∈ F, m(π) d(π) w(π)`. -/
theorem integral_discretePacketMeasure {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    (w : Θ → ℝ) :
    (∫ π, w π ∂discretePacketMeasure F mult formalDeg) =
      ∑ π ∈ F, (mult π : ℝ) * (formalDeg π : ℝ) * w π := by
  unfold discretePacketMeasure
  rw [integral_finset_sum_of_forall F _ (fun π _ ↦
    (integrable_dirac (by simp only [eNorm_lt_top])).smul_measure
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (mult π)) ENNReal.coe_ne_top))]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.coe_toReal]

/-- Set-integral evaluation of `discretePacketMeasure` on any measurable window `Ω ⊆ Θ`. -/
theorem setIntegral_discretePacketMeasure {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) [DecidablePred (· ∈ Ω)] (w : Θ → ℝ) :
    (∫ π in Ω, w π ∂discretePacketMeasure F mult formalDeg) =
      ∑ π ∈ F with π ∈ Ω, (mult π : ℝ) * (formalDeg π : ℝ) * w π := by
  rw [← integral_indicator hΩ, integral_discretePacketMeasure, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π ∈ Ω <;> simp [hπ]

/-- Full packet extraction when `∀ π ∈ F, π ∈ Ω`. -/
theorem setIntegral_discretePacketMeasure_of_subset {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    {Ω : Set Θ} (hΩ : MeasurableSet Ω) (hsub : ∀ π ∈ F, π ∈ Ω) (w : Θ → ℝ) :
    (∫ π in Ω, w π ∂discretePacketMeasure F mult formalDeg) =
      ∑ π ∈ F, (mult π : ℝ) * (formalDeg π : ℝ) * w π := by
  classical
  rw [setIntegral_discretePacketMeasure F mult formalDeg hΩ w, Finset.filter_true_of_mem hsub]

/-- Disjointness of `F` from `frontier Ω` yields `IsContinuitySet` for `discretePacketMeasure`. -/
theorem isContinuitySet_discretePacketMeasure_of_disjoint_frontier {Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) {Ω : Set Θ}
    (hdisj : ∀ π ∈ F, π ∉ frontier Ω) :
    IsContinuitySet (discretePacketMeasure F mult formalDeg) Ω := by
  rw [isContinuitySet_iff, discretePacketMeasure_apply F mult formalDeg measurableSet_frontier]
  exact Finset.sum_eq_zero fun π hπ ↦ Set.indicator_of_notMem (hdisj π hπ) _

/-- **Continuity-Set Characterization for Positive Discrete Packets**: when `mult π ≠ 0` and
`formalDeg π ≠ 0` on `F`, `IsContinuitySet (discretePacketMeasure F mult formalDeg) Ω` iff no
`π ∈ F` lies on `frontier Ω`. -/
theorem isContinuitySet_discretePacketMeasure_iff {Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (F : Finset Θ) {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0}
    (hpos : ∀ π ∈ F, mult π ≠ 0 ∧ formalDeg π ≠ 0) {Ω : Set Θ} :
    IsContinuitySet (discretePacketMeasure F mult formalDeg) Ω ↔
      ∀ π ∈ F, π ∉ frontier Ω := by
  refine ⟨fun hcont π hπ hmem ↦ ?_,
    isContinuitySet_discretePacketMeasure_of_disjoint_frontier F mult formalDeg⟩
  rw [isContinuitySet_iff, discretePacketMeasure_apply F mult formalDeg measurableSet_frontier,
    Finset.sum_eq_zero_iff] at hcont
  have hzero := hcont π hπ
  rw [Set.indicator_of_mem hmem, mul_eq_zero] at hzero
  exact hzero.elim (fun hm ↦ (hpos π hπ).1 (Nat.cast_eq_zero.mp hm))
    (fun hd ↦ (hpos π hπ).2 (ENNReal.coe_eq_zero.mp hd))

/-- Set integral decoupling on `μ_disc + μ_cont` when `μ_cont Ω = 0`. -/
theorem setIntegral_add_discretePacketMeasure_of_null {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0)
    (μ_cont : Measure Θ) {Ω : Set Θ} (hΩ : MeasurableSet Ω) (hnull : μ_cont Ω = 0)
    [DecidablePred (· ∈ Ω)] (w : Θ → ℝ) :
    (∫ π in Ω, w π ∂(discretePacketMeasure F mult formalDeg + μ_cont)) =
      ∑ π ∈ F with π ∈ Ω, (mult π : ℝ) * (formalDeg π : ℝ) * w π := by
  have hint_disc := integrable_discretePacketMeasure F mult formalDeg (Ω.indicator w)
  have hcont_zero : Ω.indicator w =ᵐ[μ_cont] 0 :=
    (ae_iff.mpr (measure_mono_null (fun θ hθ ↦ by
      by_contra hnotΩ; exact hθ (Set.indicator_of_notMem hnotΩ w)) hnull))
  have hint_cont : Integrable (Ω.indicator w) μ_cont :=
    (integrable_zero Θ ℝ μ_cont).congr hcont_zero.symm
  rw [← integral_indicator hΩ, integral_add_measure hint_disc hint_cont,
    integral_congr_ae hcont_zero]
  simp only [Pi.zero_apply, integral_zero, add_zero, integral_indicator hΩ,
    setIntegral_discretePacketMeasure F mult formalDeg hΩ w]

private lemma tendsto_linearFunctional_compact_isOpen {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    (hdense : IsSandwichDense transform μ) {K : Set Θ}
    (hK_compact : IsCompact K) (hK_open : IsOpen K) {w : Θ → ℝ} (hw : Continuous w)
    {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : IsAsymptoticallyPositiveOn transform J (K.indicator w))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ J n (transform f)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ J n (K.indicator w)) atTop (𝓝 (∫ θ in K, w θ ∂μ)) := by
  rw [← integral_indicator hK_open.measurableSet]
  refine tendsto_of_admissibleSandwich_family
    (hw.aestronglyMeasurable.indicator hK_open.measurableSet)
    (fun n ↦ (J n).comp transform) (fun n ↦ J n (K.indicator w)) htrace (fun s ↦ ?_)
    (fun {ε} hε ↦ hdense.exists_admissibleSandwich_compact_isOpen hK_compact hK_open hw hε)
  obtain ⟨r₁, hr₁_lim, hr₁⟩ := hpos.1 s.lower s.lower_le
  obtain ⟨r₂, hr₂_lim, hr₂⟩ := hpos.2 s.upper s.le_upper
  refine ⟨fun n ↦ |r₁ n| + |r₂ n|, by simpa using hr₁_lim.abs.add hr₂_lim.abs, ?_⟩
  filter_upwards [hr₁, hr₂] with n h₁ h₂
  simp only [LinearMap.comp_apply]
  exact ⟨by linarith [le_abs_self (r₁ n), abs_nonneg (r₂ n)],
    by linarith [le_abs_self (r₂ n), abs_nonneg (r₁ n)]⟩

private lemma tendsto_setIntegral_of_tight_sandwiches {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) {w : Θ → ℝ} (hw : Continuous w)
    (htight : ∀ {ε : ℝ}, 0 < ε → ∃ s : AdmissibleSandwich transform μ (Ω.indicator w), s.gap < ε)
    {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜, Integrable (transform f) μ → ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜, Integrable (transform f) μ →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop (𝓝 (∫ θ, transform f θ ∂μ))) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop (𝓝 (∫ θ in Ω, w θ ∂μ)) := by
  rw [← integral_indicator hΩ_meas, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, hs_gap⟩ := htight hε2
  have hg_meas : AEStronglyMeasurable (Ω.indicator w) μ := hw.aestronglyMeasurable.indicator hΩ_meas
  have hIl := s.integral_lower_le hg_meas
  have hIu := s.integral_le_upper hg_meas
  have hgap_sub := s.gap_eq_sub
  filter_upwards [hint s.lower s.integrable_lower, hint s.upper s.integrable_upper,
    Metric.tendsto_nhds.mp (htrace s.lower s.integrable_lower) (ε / 2) hε2,
    Metric.tendsto_nhds.mp (htrace s.upper s.integrable_upper) (ε / 2) hε2] with
    n hlow_int hupp_int hlow hupp
  have hbds := setIntegral_bounds_of_admissibleSandwich hΩ_meas hw.aestronglyMeasurable s
    hlow_int hupp_int
  rw [Real.dist_eq] at hlow hupp ⊢
  refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith [(abs_lt.mp hlow).1, (abs_lt.mp hupp).2, hbds.1, hbds.2]

/-- **Sauvageot's Clopen Discrete-Packet Trace Isolation Theorem (Linear Functional Form)**:
for `μ = discretePacketMeasure F mult formalDeg + μ_cont` on a Hausdorff Borel space `Θ` and
compact open `Θ_disc ⊇ F` with `μ_cont Θ_disc = 0`, any `L¹(μ)`-sandwich-dense transform isolates
`J_n(Θ_disc.indicator w) → ∑_{π ∈ F} m(π) d(π) w(π)` without regularity hypotheses on `μ_cont`. -/
theorem sauvageot_discretePacket_clopen_trace_isolation {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0}
    {μ_cont : Measure Θ}
    (hdense : IsSandwichDense transform (discretePacketMeasure F mult formalDeg + μ_cont))
    {Θ_disc : Set Θ} (hdisc_compact : IsCompact Θ_disc) (hdisc_open : IsOpen Θ_disc)
    (hF_sub : ∀ π ∈ F, π ∈ Θ_disc) (hcont_null : μ_cont Θ_disc = 0)
    {w : Θ → ℝ} (hw : Continuous w) {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : IsAsymptoticallyPositiveOn transform J (Θ_disc.indicator w))
    (htrace : ∀ f : 𝒜,
      Integrable (transform f) (discretePacketMeasure F mult formalDeg + μ_cont) →
      Tendsto (fun n ↦ J n (transform f)) atTop
        (𝓝 (∫ θ, transform f θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)))) :
    Tendsto (fun n ↦ J n (Θ_disc.indicator w)) atTop
      (𝓝 (∑ π ∈ F, (mult π : ℝ) * (formalDeg π : ℝ) * w π)) := by
  classical
  have hlim := tendsto_linearFunctional_compact_isOpen hdense hdisc_compact hdisc_open hw
    hpos htrace
  rwa [setIntegral_add_discretePacketMeasure_of_null F mult formalDeg μ_cont
    hdisc_open.measurableSet hcont_null w, Finset.filter_true_of_mem hF_sub] at hlim

/-- **Sauvageot's Clopen Discrete-Packet Isolation Theorem (Measure Sequence Form)**:
under the hypotheses of `sauvageot_discretePacket_clopen_trace_isolation`,
`∫_{Θ_disc} w d(ν n) → ∑_{π ∈ F} m(π) d(π) w(π)`. -/
theorem sauvageot_discretePacket_clopen_measure_isolation {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0}
    {μ_cont : Measure Θ}
    (hdense : IsSandwichDense transform (discretePacketMeasure F mult formalDeg + μ_cont))
    {Θ_disc : Set Θ} (hdisc_compact : IsCompact Θ_disc) (hdisc_open : IsOpen Θ_disc)
    (hF_sub : ∀ π ∈ F, π ∈ Θ_disc) (hcont_null : μ_cont Θ_disc = 0)
    {w : Θ → ℝ} (hw : Continuous w) {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜,
      Integrable (transform f) (discretePacketMeasure F mult formalDeg + μ_cont) →
      ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜,
      Integrable (transform f) (discretePacketMeasure F mult formalDeg + μ_cont) →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop
        (𝓝 (∫ θ, transform f θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)))) :
    Tendsto (fun n ↦ ∫ θ in Θ_disc, w θ ∂(ν n)) atTop
      (𝓝 (∑ π ∈ F, (mult π : ℝ) * (formalDeg π : ℝ) * w π)) := by
  classical
  have hlim := tendsto_setIntegral_of_tight_sandwiches hdisc_open.measurableSet hw
    (fun {ε} hε ↦ hdense.exists_admissibleSandwich_compact_isOpen hdisc_compact hdisc_open hw hε)
    hint htrace
  rwa [setIntegral_add_discretePacketMeasure_of_null F mult formalDeg μ_cont
    hdisc_open.measurableSet hcont_null w, Finset.filter_true_of_mem hF_sub] at hlim

/-- **Arthur–Sauvageot Isolated Discrete-Series Multiplicity Extraction**: when `{π₀}` is open in
`Θ` (`π₀ ∈ F`), `μ_cont {π₀} = 0`, and `formalDeg π₀ ≠ 0`, `(formalDeg π₀ : ℝ)⁻¹ * J_n(1_{{π₀}})`
converges to the automorphic multiplicity `(mult π₀ : ℝ)`. -/
theorem sauvageot_isolated_atom_multiplicity_extraction {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0}
    {μ_cont : Measure Θ}
    (hdense : IsSandwichDense transform (discretePacketMeasure F mult formalDeg + μ_cont))
    {π₀ : Θ} (hπ₀_mem : π₀ ∈ F) (hπ₀_open : IsOpen ({π₀} : Set Θ))
    (hcont_null : μ_cont ({π₀} : Set Θ) = 0) (hd_ne : formalDeg π₀ ≠ 0)
    {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : IsAsymptoticallyPositiveOn transform J (({π₀} : Set Θ).indicator 1))
    (htrace : ∀ f : 𝒜,
      Integrable (transform f) (discretePacketMeasure F mult formalDeg + μ_cont) →
      Tendsto (fun n ↦ J n (transform f)) atTop
        (𝓝 (∫ θ, transform f θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)))) :
    Tendsto (fun n ↦ (formalDeg π₀ : ℝ)⁻¹ * J n (({π₀} : Set Θ).indicator 1)) atTop
      (𝓝 (mult π₀ : ℝ)) := by
  classical
  have hraw := tendsto_linearFunctional_compact_isOpen hdense isCompact_singleton hπ₀_open
    (w := (1 : Θ → ℝ)) continuous_const hpos htrace
  rw [setIntegral_add_discretePacketMeasure_of_null F mult formalDeg μ_cont
    hπ₀_open.measurableSet hcont_null (1 : Θ → ℝ)] at hraw
  have hfilt : ({π ∈ F | π ∈ ({π₀} : Set Θ)} : Finset Θ) = {π₀} :=
    Finset.ext fun π ↦ by
      simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hπ₀_mem, h⟩⟩
  rw [hfilt, Finset.sum_singleton, Pi.one_apply, mul_one] at hraw
  have hd_real_ne : (formalDeg π₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hd_ne
  have hmul := tendsto_const_nhds (x := (formalDeg π₀ : ℝ)⁻¹).mul hraw
  have hcancel : (formalDeg π₀ : ℝ)⁻¹ * ((mult π₀ : ℝ) * (formalDeg π₀ : ℝ)) = (mult π₀ : ℝ) := by
    field_simp [hd_real_ne]
  rwa [hcancel] at hmul

/-- **Unconditional `C_c(Θ, ℝ)` Isolated Discrete-Series Multiplicity Extraction** (Arthur 1989,
§6; Sauvageot 1997, §7): on `[IsFiniteMeasureOnCompacts μ_cont]`, positive linear functionals
`J n` (`0 ≤ h → 0 ≤ J n h`) converging on `C_c(Θ, ℝ)` to `discretePacketMeasure F mult formalDeg +
μ_cont` satisfy `(formalDeg π₀ : ℝ)⁻¹ * J n (1_{{π₀}}) → mult π₀` at any open singleton `{π₀}`
(`π₀ ∈ F`, `μ_cont {π₀} = 0`, `formalDeg π₀ ≠ 0`). -/
theorem sauvageot_isolated_atom_multiplicity_extraction_compactlySupported {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0}
    {μ_cont : Measure Θ} [IsFiniteMeasureOnCompacts μ_cont]
    {π₀ : Θ} (hπ₀_mem : π₀ ∈ F) (hπ₀_open : IsOpen ({π₀} : Set Θ))
    (hcont_null : μ_cont ({π₀} : Set Θ) = 0) (hd_ne : formalDeg π₀ ≠ 0)
    {J : ℕ → (Θ → ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ (n : ℕ) (h : Θ → ℝ), (∀ θ, 0 ≤ h θ) → 0 ≤ J n h)
    (htrace : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      Tendsto (fun n ↦ J n φ) atTop
        (𝓝 (∫ θ, φ θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)))) :
    Tendsto (fun n ↦ (formalDeg π₀ : ℝ)⁻¹ * J n (({π₀} : Set Θ).indicator 1)) atTop
      (𝓝 (mult π₀ : ℝ)) := by
  have hdense : IsSandwichDense (compactlySupportedToFun Θ)
      (discretePacketMeasure F mult formalDeg + μ_cont) := fun φ _ hε ↦ by
    have hint : Integrable (⇑φ) (discretePacketMeasure F mult formalDeg + μ_cont) :=
      integrable_add_measure.mpr ⟨integrable_discretePacketMeasure F mult formalDeg φ,
        φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport⟩
    exact ⟨{ lower := φ, upper := φ, lower_le := fun _ ↦ le_refl _, le_upper := fun _ ↦ le_refl _,
             integrable_lower := hint, integrable_upper := hint },
      by rw [AdmissibleSandwich.gap_eq_sub, sub_self]; exact hε⟩
  exact sauvageot_isolated_atom_multiplicity_extraction hdense hπ₀_mem hπ₀_open hcont_null hd_ne
    (isAsymptoticallyPositiveOn_of_nonneg (compactlySupportedToFun Θ) hpos _) (fun φ _ ↦ htrace φ)

private lemma exists_zero_gap_bump_at_point {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω)) {π : Θ} (hπ : π ∉ frontier Ω) :
    ∃ φ_low φ_upp : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ_low θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
      (∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ) ∧
      φ_upp π - φ_low π = 0 := by
  obtain ⟨K', hK', hsub_K'⟩ := exists_compact_superset hΩ_compact
  by_cases hπΩ : π ∈ Ω
  · have hπ_int : π ∈ interior Ω := by by_contra hn; exact hπ ⟨subset_closure hπΩ, hn⟩
    obtain ⟨u₀, _, hu₀_1, hind_u₀⟩ := exists_upper_bump_in_compact hΩ_compact
    obtain ⟨g, hg_zero, hg_one, hg_Icc⟩ := exists_continuous_zero_one_of_isCompact
      isCompact_singleton isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (Set.singleton_subset_iff.mpr hπ_int))
    have hsupp : Function.support (fun θ ↦ 1 - g θ) ⊆ K' := fun θ hθ ↦ by
      by_contra hnotK'
      have h1 : g θ = 1 := hg_one fun hint ↦
        hnotK' (interior_subset (hsub_K' (interior_subset_closure hint)))
      exact hθ (by simp only [h1, sub_self])
    let l : CompactlySupportedContinuousMap Θ ℝ :=
      ⟨⟨fun θ ↦ 1 - g θ, continuous_const.sub g.continuous⟩,
        HasCompactSupport.of_support_subset_isCompact hK' hsupp⟩
    refine ⟨l, u₀, fun θ ↦ sub_nonneg.mpr (hg_Icc θ).2, hu₀_1, fun θ ↦ ⟨?_, hind_u₀ θ⟩, ?_⟩
    · by_cases hθ : θ ∈ interior Ω
      · rw [Set.indicator_of_mem (interior_subset hθ), Pi.one_apply]
        exact sub_le_self 1 (hg_Icc θ).1
      · have h1 : g θ = 1 := hg_one hθ
        change 1 - g θ ≤ Ω.indicator (1 : Θ → ℝ) θ; rw [h1, sub_self]
        by_cases hθΩ : θ ∈ Ω <;> simp [hθΩ, zero_le_one]
    · have hu_eq : u₀ π = 1 :=
        le_antisymm (hu₀_1 π) (by simpa [Set.indicator_of_mem hπΩ] using hind_u₀ π)
      have h0 : g π = 0 := hg_zero (Set.mem_singleton π)
      change u₀ π - (1 - g π) = 0; rw [hu_eq, h0, sub_zero, sub_self]
  · have hπ_not_cl : π ∉ closure Ω := fun hcl ↦ hπ ⟨hcl, fun hint ↦ hπΩ (interior_subset hint)⟩
    have hU_open : IsOpen (interior K' \ {π}) := isOpen_interior.sdiff isClosed_singleton
    have hcl_sub : closure Ω ⊆ interior K' \ {π} := fun θ hθ ↦
      ⟨hsub_K' hθ, fun hθπ ↦ hπ_not_cl (Set.mem_singleton_iff.mp hθπ ▸ hθ)⟩
    obtain ⟨g, hg_zero, hg_one, hg_Icc⟩ := exists_continuous_zero_one_of_isCompact
      hΩ_compact hU_open.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hcl_sub)
    have hsupp : Function.support (fun θ ↦ 1 - g θ) ⊆ K' := fun θ hθ ↦ by
      by_contra hnotK'
      have h1 : g θ = 1 := hg_one fun hU ↦ hnotK' (interior_subset hU.1)
      exact hθ (by simp only [h1, sub_self])
    let u : CompactlySupportedContinuousMap Θ ℝ :=
      ⟨⟨fun θ ↦ 1 - g θ, continuous_const.sub g.continuous⟩,
        HasCompactSupport.of_support_subset_isCompact hK' hsupp⟩
    refine ⟨0, u, fun _ ↦ le_refl 0, fun θ ↦ sub_le_self 1 (hg_Icc θ).1, fun θ ↦ ⟨?_, ?_⟩, ?_⟩
    · by_cases hθ : θ ∈ Ω <;> simp [CompactlySupportedContinuousMap.coe_zero, hθ, zero_le_one]
    · by_cases hθ : θ ∈ Ω
      · have h0 : g θ = 0 := hg_zero (subset_closure hθ)
        change Ω.indicator (1 : Θ → ℝ) θ ≤ 1 - g θ
        rw [Set.indicator_of_mem hθ, Pi.one_apply, h0, sub_zero]
      · rw [Set.indicator_of_notMem hθ]; exact sub_nonneg.mpr (hg_Icc θ).2
    · have h1 : g π = 1 := hg_one fun hU ↦ hU.2 (Set.mem_singleton π)
      change (1 - g π) - 0 = 0; rw [h1, sub_self, sub_zero]

private lemma exists_mixed_indicator_one_bumps {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (F : Finset Θ) (mult : Θ → ℕ) (formalDeg : Θ → ℝ≥0) (μ_cont : Measure Θ)
    [IsFiniteMeasureOnCompacts μ_cont] [μ_cont.OuterRegular] [μ_cont.InnerRegularCompactLTTop]
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω))
    (hdisj_F : ∀ π ∈ F, π ∉ frontier Ω) (hcont_Ω : IsContinuitySet μ_cont Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ_low φ_upp : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ_low θ) ∧ (∀ θ, φ_upp θ ≤ 1) ∧
      (∀ θ, φ_low θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ φ_upp θ) ∧
      ∫ θ, (φ_upp θ - φ_low θ) ∂(discretePacketMeasure F mult formalDeg + μ_cont) < ε := by
  classical
  obtain ⟨lc, uc, hlc_0, huc_1, hbrc, hgapc⟩ :=
    exists_compactlySupported_sandwich_indicator_one μ_cont hΩ_compact hcont_Ω hε
  suffices ∀ S : Finset Θ, (∀ π ∈ S, π ∉ frontier Ω) →
      ∃ l u : CompactlySupportedContinuousMap Θ ℝ,
        (∀ θ, 0 ≤ l θ) ∧ (∀ θ, u θ ≤ 1) ∧
        (∀ θ, l θ ≤ Ω.indicator (1 : Θ → ℝ) θ ∧ Ω.indicator (1 : Θ → ℝ) θ ≤ u θ) ∧
        (∀ θ, lc θ ≤ l θ) ∧ (∀ θ, u θ ≤ uc θ) ∧ ∀ π ∈ S, u π - l π = 0 by
    obtain ⟨l, u, h0, h1, hbr, hlc_l, hu_uc, hzero⟩ := this F hdisj_F
    refine ⟨l, u, h0, h1, hbr, ?_⟩
    rw [integral_add_measure (integrable_discretePacketMeasure F mult formalDeg _)
      (cc_sub_integrable μ_cont u l), integral_discretePacketMeasure,
      Finset.sum_eq_zero (fun π hπ ↦ by rw [hzero π hπ, mul_zero]), zero_add]
    exact (integral_mono (cc_sub_integrable μ_cont u l) (cc_sub_integrable μ_cont uc lc)
      fun θ ↦ sub_le_sub (hu_uc θ) (hlc_l θ)).trans_lt hgapc
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ ↦ ⟨lc, uc, hlc_0, huc_1, hbrc, fun _ ↦ le_refl _, fun _ ↦ le_refl _,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a T ha ih =>
    intro hS
    obtain ⟨lT, uT, hlT_0, huT_1, hbrT, hlc_lT, huT_uc, hzero_T⟩ :=
      ih (fun π hπ ↦ hS π (Finset.mem_insert_of_mem hπ))
    obtain ⟨la, ua, _, _, hbra, hzero_a⟩ :=
      exists_zero_gap_bump_at_point hΩ_compact (hS a (Finset.mem_insert_self a T))
    refine ⟨ccMax lT la, ccMin uT ua,
      fun θ ↦ (hlT_0 θ).trans (le_max_left _ _), fun θ ↦ (min_le_left _ _).trans (huT_1 θ),
      fun θ ↦ ⟨max_le (hbrT θ).1 (hbra θ).1, le_min (hbrT θ).2 (hbra θ).2⟩,
      fun θ ↦ (hlc_lT θ).trans (le_max_left _ _), fun θ ↦ (min_le_left _ _).trans (huT_uc θ),
      fun π hπ ↦ ?_⟩
    have hnonneg : 0 ≤ min (uT π) (ua π) - max (lT π) (la π) :=
      sub_nonneg.mpr ((max_le (hbrT π).1 (hbra π).1).trans (le_min (hbrT π).2 (hbra π).2))
    rcases Finset.mem_insert.mp hπ with rfl | hπT
    · exact le_antisymm
        ((sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans_eq hzero_a) hnonneg
    · exact le_antisymm
        ((sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans_eq (hzero_T π hπT)) hnonneg

/-- **Admissible Sandwich Existence on Mixed Discrete-Plus-Radon Plancherel Spaces**:
for `μ = discretePacketMeasure F mult formalDeg + μ_cont` with Radon `μ_cont`, relatively compact
`Ω` satisfying `∀ π ∈ F, π ∉ frontier Ω` and `IsContinuitySet μ_cont Ω`, and continuous `w`,
`Ω.indicator w` admits `ε`-tight admissible spectral sandwiches on `μ`. -/
theorem IsSandwichDense.exists_admissibleSandwich_mixed_plancherel {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}
    {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0} {μ_cont : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_cont] [μ_cont.OuterRegular] [μ_cont.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform (discretePacketMeasure F mult formalDeg + μ_cont))
    {Ω : Set Θ} (hΩ_compact : IsCompact (closure Ω))
    (hdisj_F : ∀ π ∈ F, π ∉ frontier Ω) (hcont_Ω : IsContinuitySet μ_cont Ω)
    {w : Θ → ℝ} (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform (discretePacketMeasure F mult formalDeg + μ_cont)
        (Ω.indicator w), s.gap < ε := by
  have hCc_int : ∀ ψ : CompactlySupportedContinuousMap Θ ℝ,
      Integrable (⇑ψ) (discretePacketMeasure F mult formalDeg + μ_cont) := fun ψ ↦
    integrable_add_measure.mpr ⟨integrable_discretePacketMeasure F mult formalDeg ψ,
      ψ.toContinuousMap.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport⟩
  have hnonneg_Cc : ∀ {g : Θ → ℝ}, Continuous g → (∀ θ, 0 ≤ g θ) → ∀ {δ : ℝ}, 0 < δ →
      ∃ sc : AdmissibleSandwich (compactlySupportedToFun Θ)
        (discretePacketMeasure F mult formalDeg + μ_cont) (Ω.indicator g), sc.gap < δ := by
    intro g hg_cont hg_0 δ hδ
    obtain ⟨φ_low, φ_upp, hφ_low_0, _, hbr, _⟩ :=
      exists_mixed_indicator_one_bumps F mult formalDeg μ_cont hΩ_compact hdisj_F hcont_Ω
        zero_lt_one
    obtain ⟨M₀, hM₀⟩ := φ_upp.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      hg_cont.continuousOn
    set M : ℝ := max M₀ 0 + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨l₁, u₁, _, _, hbr₁, hgap₁⟩ :=
      exists_mixed_indicator_one_bumps F mult formalDeg μ_cont hΩ_compact hdisj_F hcont_Ω
        (div_pos hδ hM_pos)
    let l := ccMax φ_low l₁
    let u := ccMin φ_upp u₁
    let ψ_low : CompactlySupportedContinuousMap Θ ℝ :=
      ⟨⟨fun θ ↦ l θ * g θ, l.toContinuousMap.continuous.mul hg_cont⟩,
        l.hasCompactSupport.mul_right⟩
    let ψ_upp : CompactlySupportedContinuousMap Θ ℝ :=
      ⟨⟨fun θ ↦ u θ * g θ, u.toContinuousMap.continuous.mul hg_cont⟩,
        u.hasCompactSupport.mul_right⟩
    have hl_le : ∀ θ, l θ ≤ Ω.indicator (1 : Θ → ℝ) θ := fun θ ↦ max_le (hbr θ).1 (hbr₁ θ).1
    have hle_u : ∀ θ, Ω.indicator (1 : Θ → ℝ) θ ≤ u θ := fun θ ↦ le_min (hbr θ).2 (hbr₁ θ).2
    have hl_0 : ∀ θ, 0 ≤ l θ := fun θ ↦ (hφ_low_0 θ).trans (le_max_left _ _)
    refine ⟨{
      lower := ψ_low, upper := ψ_upp
      lower_le := fun θ ↦ by
        change l θ * g θ ≤ Ω.indicator g θ
        by_cases hθ : θ ∈ Ω
        · rw [Set.indicator_of_mem hθ]
          exact (mul_le_mul_of_nonneg_right
            (by simpa [Set.indicator_of_mem hθ] using hl_le θ) (hg_0 θ)).trans_eq (one_mul (g θ))
        · have h0 : l θ = 0 :=
            le_antisymm (by simpa [Set.indicator_of_notMem hθ] using hl_le θ) (hl_0 θ)
          rw [Set.indicator_of_notMem hθ, h0, zero_mul]
      le_upper := fun θ ↦ by
        change Ω.indicator g θ ≤ u θ * g θ
        by_cases hθ : θ ∈ Ω
        · rw [Set.indicator_of_mem hθ]
          exact (one_mul (g θ)).symm.trans_le (mul_le_mul_of_nonneg_right
            (by simpa [Set.indicator_of_mem hθ] using hle_u θ) (hg_0 θ))
        · rw [Set.indicator_of_notMem hθ]
          exact mul_nonneg (by simpa [Set.indicator_of_notMem hθ] using hle_u θ) (hg_0 θ)
      integrable_lower := hCc_int ψ_low, integrable_upper := hCc_int ψ_upp }, ?_⟩
    rw [AdmissibleSandwich.gap_eq_integral_sub]
    have hpt : ∀ θ, (u θ * g θ - l θ * g θ) ≤ M * (u₁ θ - l₁ θ) := fun θ ↦ by
      have hdiff_le : u θ - l θ ≤ u₁ θ - l₁ θ :=
        sub_le_sub (min_le_right (φ_upp θ) (u₁ θ)) (le_max_right (φ_low θ) (l₁ θ))
      have hdiff_0 : 0 ≤ u θ - l θ := sub_nonneg.mpr ((hl_le θ).trans (hle_u θ))
      by_cases hθK : θ ∈ tsupport φ_upp
      · have hgM : g θ ≤ M := ((le_abs_self (g θ)).trans
          (by simpa [Real.norm_eq_abs] using hM₀ θ hθK)).trans
          ((le_max_left M₀ 0).trans (by linarith))
        calc
          u θ * g θ - l θ * g θ = (u θ - l θ) * g θ := by ring
          _ ≤ (u₁ θ - l₁ θ) * M := (mul_le_mul_of_nonneg_left hgM hdiff_0).trans
              (mul_le_mul_of_nonneg_right hdiff_le hM_pos.le)
          _ = M * (u₁ θ - l₁ θ) := mul_comm _ _
      · have hu_0 : u θ = 0 := le_antisymm
          ((min_le_left _ _).trans_eq (image_eq_zero_of_notMem_tsupport hθK))
          ((hl_0 θ).trans ((hl_le θ).trans (hle_u θ)))
        have hl_eq_0 : l θ = 0 := le_antisymm (((hl_le θ).trans (hle_u θ)).trans_eq hu_0) (hl_0 θ)
        simpa only [hu_0, hl_eq_0, zero_mul, sub_self] using
          mul_nonneg hM_pos.le (hdiff_0.trans hdiff_le)
    calc
      (∫ θ, (u θ * g θ - l θ * g θ) ∂(discretePacketMeasure F mult formalDeg + μ_cont))
        ≤ ∫ θ, M * (u₁ θ - l₁ θ) ∂(discretePacketMeasure F mult formalDeg + μ_cont) :=
          integral_mono ((hCc_int ψ_upp).sub (hCc_int ψ_low))
            (((hCc_int u₁).sub (hCc_int l₁)).const_mul M) hpt
      _ = M * ∫ θ, (u₁ θ - l₁ θ) ∂(discretePacketMeasure F mult formalDeg + μ_cont) :=
          integral_const_mul M _
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hgap₁ hM_pos
      _ = δ := mul_div_cancel₀ δ hM_pos.ne'
  have hε6 : 0 < ε / 6 := by linarith
  have hε3 : 0 < ε / 3 := by linarith
  let w_pos : Θ → ℝ := fun θ ↦ max (w θ) 0
  let w_neg : Θ → ℝ := fun θ ↦ max (-w θ) 0
  obtain ⟨s₁, hs₁⟩ := hnonneg_Cc (g := w_pos) (hw.max continuous_const)
    (fun _ ↦ le_max_right _ _) hε6
  obtain ⟨s₂, hs₂⟩ := hnonneg_Cc (g := w_neg) (hw.neg.max continuous_const)
    (fun _ ↦ le_max_right _ _) hε6
  have hdecomp : Ω.indicator w = Ω.indicator w_pos - Ω.indicator w_neg := by
    ext θ; by_cases hθ : θ ∈ Ω
    · simp only [Set.indicator_of_mem hθ, Pi.sub_apply, w_pos, w_neg]
      rcases le_total 0 (w θ) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    · simp only [Set.indicator_of_notMem hθ, Pi.sub_apply, sub_zero]
  rw [hdecomp]
  let sc := s₁.sub s₂
  have hsc_gap : sc.gap < ε / 3 := by
    change (s₁.sub s₂).gap < ε / 3; rw [AdmissibleSandwich.gap_sub]; linarith
  obtain ⟨s_low, hs_low⟩ := hdense sc.lower hε3
  obtain ⟨s_upp, hs_upp⟩ := hdense sc.upper hε3
  refine ⟨AdmissibleSandwich.trans sc.lower_le sc.le_upper s_low s_upp, ?_⟩
  have htrans := AdmissibleSandwich.gap_trans_le sc.lower_le sc.le_upper sc.integrable_lower
    sc.integrable_upper s_low s_upp
  rw [← AdmissibleSandwich.gap_eq_integral_sub sc] at htrans
  exact htrans.trans_lt ((add_lt_add (add_lt_add hsc_gap hs_low) hs_upp).trans_eq (by ring))

/-- **Sauvageot Mixed Discrete-Plus-Continuous Plancherel Equidistribution Theorem**:
for `μ = discretePacketMeasure F mult formalDeg + μ_cont` with Radon `μ_cont`, measurable
relatively compact `Ω` (`∀ π ∈ F, π ∉ frontier Ω`, `IsContinuitySet μ_cont Ω`), and continuous `w`,
`∫_Ω w d(ν n) → (∑_{π ∈ F ∩ Ω} m(π) d(π) w(π)) + ∫_Ω w dμ_cont`. -/
theorem sauvageot_mixed_plancherel_window_isolation {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}
    {F : Finset Θ} {mult : Θ → ℕ} {formalDeg : Θ → ℝ≥0} {μ_cont : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_cont] [μ_cont.OuterRegular] [μ_cont.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform (discretePacketMeasure F mult formalDeg + μ_cont))
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hdisj_F : ∀ π ∈ F, π ∉ frontier Ω) (hcont_Ω : IsContinuitySet μ_cont Ω)
    [DecidablePred (· ∈ Ω)] {w : Θ → ℝ} (hw : Continuous w) {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜,
      Integrable (transform f) (discretePacketMeasure F mult formalDeg + μ_cont) →
      ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜,
      Integrable (transform f) (discretePacketMeasure F mult formalDeg + μ_cont) →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop
        (𝓝 (∫ θ, transform f θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)))) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop
      (𝓝 ((∑ π ∈ F with π ∈ Ω, (mult π : ℝ) * (formalDeg π : ℝ) * w π) +
        ∫ θ in Ω, w θ ∂μ_cont)) := by
  obtain ⟨s₀, _⟩ := hdense.exists_admissibleSandwich_mixed_plancherel hΩ_compact hdisj_F
    hcont_Ω hw zero_lt_one
  obtain ⟨hdisc_int, hcont_int⟩ := integrable_add_measure.mp
    (s₀.integrable_target (hw.aestronglyMeasurable.indicator hΩ_meas))
  have htarget_eq : (∫ θ in Ω, w θ ∂(discretePacketMeasure F mult formalDeg + μ_cont)) =
      (∑ π ∈ F with π ∈ Ω, (mult π : ℝ) * (formalDeg π : ℝ) * w π) + ∫ θ in Ω, w θ ∂μ_cont := by
    rw [← integral_indicator hΩ_meas, integral_add_measure hdisc_int hcont_int,
      integral_indicator hΩ_meas, setIntegral_discretePacketMeasure F mult formalDeg hΩ_meas w,
      integral_indicator hΩ_meas]
  rw [← htarget_eq]
  exact tendsto_setIntegral_of_tight_sandwiches hΩ_meas hw
    (fun {ε} hε ↦ hdense.exists_admissibleSandwich_mixed_plancherel hΩ_compact hdisj_F
      hcont_Ω hw hε) hint htrace

end DiscretePacketMultiplicityIsolation

/-! ### 5. Concrete Ground Realizations and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

private lemma isSandwichDense_cc_of_integrable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    {μ : Measure Θ} (hint : ∀ φ : CompactlySupportedContinuousMap Θ ℝ, Integrable (⇑φ) μ) :
    IsSandwichDense (compactlySupportedToFun Θ) μ := fun φ _ hε ↦
  ⟨{ lower := φ, upper := φ, lower_le := fun _ ↦ le_refl _, le_upper := fun _ ↦ le_refl _,
     integrable_lower := hint φ, integrable_upper := hint φ }, by
    rw [AdmissibleSandwich.gap_eq_sub, sub_self]; exact hε⟩

/-- **Concrete Mixed Discrete-Plus-Continuous Realization on `ℝ`**: for
`μ = discretePacketMeasure {1 / 2} (fun _ ↦ 2) (fun _ ↦ 3 / 2) + volume` and `Ω = [0, 1]`, `Ω` is
a `μ`-continuity set, `C_c(ℝ, ℝ)` is `L¹(μ)`-sandwich-dense, `Ω.indicator 1` admits `ε`-tight
sandwiches with additive stratum gap decomposition, and `(ν n).real Ω → 4` along
`ν n = μ_disc + (1 + (n + 1)⁻¹) • volume`. -/
theorem exists_mixed_leviStratum_plancherel_isolation :
    let μ_disc : Measure ℝ :=
      discretePacketMeasure ({(1 / 2 : ℝ)} : Finset ℝ) (fun _ ↦ 2) (fun _ ↦ (3 / 2 : ℝ≥0))
    let μ : Measure ℝ := μ_disc + (volume : Measure ℝ)
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    let ν : ℕ → Measure ℝ :=
      fun n ↦ μ_disc + ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) • (volume : Measure ℝ)
    IsContinuitySet μ Ω ∧ IsSandwichDense (compactlySupportedToFun ℝ) μ ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) μ (Ω.indicator 1),
          s.gap < ε ∧ s.gap = s.toAddLeft.gap + s.toAddRight.gap) ∧
      Tendsto (fun n ↦ (ν n).real Ω) atTop (𝓝 4) := by
  dsimp only
  let μ_disc : Measure ℝ :=
    discretePacketMeasure ({(1 / 2 : ℝ)} : Finset ℝ) (fun _ ↦ 2) (fun _ ↦ (3 / 2 : ℝ≥0))
  let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
  have hhalf_not_front : ∀ π ∈ ({(1 / 2 : ℝ)} : Finset ℝ), π ∉ frontier Ω := fun π hπ ↦ by
    rw [Finset.mem_singleton.mp hπ, frontier_Icc zero_le_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
  have hleb_cont : IsContinuitySet (volume : Measure ℝ) Ω := by
    rw [isContinuitySet_iff, frontier_Icc zero_le_one]
    exact measure_union_null (s := {0}) (t := {1}) Real.volume_singleton Real.volume_singleton
  have hμ_cont : IsContinuitySet (μ_disc + volume) Ω :=
    (isContinuitySet_discretePacketMeasure_of_disjoint_frontier {(1 / 2 : ℝ)} (fun _ ↦ 2)
      (fun _ ↦ (3 / 2 : ℝ≥0)) hhalf_not_front).add_measure hleb_cont
  have hdense : IsSandwichDense (compactlySupportedToFun ℝ) (μ_disc + volume) :=
    isSandwichDense_cc_of_integrable fun φ ↦ integrable_add_measure.mpr
      ⟨integrable_discretePacketMeasure _ _ _ φ,
        φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport⟩
  have hΩ_compact : IsCompact (closure Ω) := by rw [closure_Icc]; exact isCompact_Icc
  refine ⟨hμ_cont, hdense, fun {ε} hε ↦ ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hdense.exists_admissibleSandwich_mixed_plancherel hΩ_compact
      hhalf_not_front hleb_cont (w := (1 : ℝ → ℝ)) continuous_const hε
    exact ⟨s, hs, s.gap_eq_add_of_add_measure⟩
  · classical
    let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    let ν : ℕ → Measure ℝ := fun n ↦ μ_disc + ENNReal.ofReal (c n) • (volume : Measure ℝ)
    have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by positivity
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hmain := sauvageot_mixed_plancherel_window_isolation hdense measurableSet_Icc hΩ_compact
      hhalf_not_front hleb_cont (w := (1 : ℝ → ℝ)) continuous_const (ν := ν)
      (fun f hf ↦ Eventually.of_forall fun n ↦ by
        obtain ⟨hd, hl⟩ := integrable_add_measure.mp hf
        exact integrable_add_measure.mpr ⟨hd, hl.smul_measure ENNReal.ofReal_ne_top⟩)
      (fun f hf ↦ by
        obtain ⟨hd, hl⟩ := integrable_add_measure.mp hf
        have hfun : (fun n ↦ ∫ θ, compactlySupportedToFun ℝ f θ ∂(ν n)) =
            fun n ↦ (∫ θ, compactlySupportedToFun ℝ f θ ∂μ_disc) +
              c n * ∫ θ, compactlySupportedToFun ℝ f θ ∂(volume : Measure ℝ) := funext fun n ↦ by
          rw [integral_add_measure hd (hl.smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, ENNReal.toReal_ofReal (hc_nonneg n), smul_eq_mul]
        rw [hfun, integral_add_measure hd hl]
        exact tendsto_const_nhds.add (by simpa only [one_mul] using hc_lim.mul tendsto_const_nhds))
    have hfun_eq : (fun n ↦ ∫ θ in Ω, (1 : ℝ → ℝ) θ ∂(ν n)) = fun n ↦ (ν n).real Ω :=
      funext fun n ↦ by
        rw [← integral_indicator measurableSet_Icc, integral_indicator_one measurableSet_Icc]
    have hhalf_mem : (1 / 2 : ℝ) ∈ Ω := by constructor <;> norm_num
    have hrhs_eq : (∑ π ∈ ({(1 / 2 : ℝ)} : Finset ℝ) with π ∈ Ω,
          ((2 : ℕ) : ℝ) * ((3 / 2 : ℝ≥0) : ℝ) * (1 : ℝ → ℝ) π) +
        (∫ θ in Ω, (1 : ℝ → ℝ) θ ∂(volume : Measure ℝ)) = 4 := by
      have hfilt : ({π ∈ ({(1 / 2 : ℝ)} : Finset ℝ) | π ∈ Ω} : Finset ℝ) = {1 / 2} :=
        Finset.ext fun π ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).1, fun h ↦
          Finset.mem_filter.mpr ⟨h, Finset.mem_singleton.mp h ▸ hhalf_mem⟩⟩
      have hvol : (∫ θ in Ω, (1 : ℝ → ℝ) θ ∂(volume : Measure ℝ)) = 1 := by
        rw [← integral_indicator measurableSet_Icc, integral_indicator_one measurableSet_Icc]
        simp only [Measure.real, Real.volume_Icc]; norm_num
      rw [hfilt, Finset.sum_singleton, hvol, Pi.one_apply]; push_cast; norm_num
    rwa [hfun_eq, hrhs_eq] at hmain

/-- **Concrete Clopen Discrete-Packet Multiplicity Extraction on `ℤ`**: for `F = {0, 1}` with
`m(0) = 3`, `m(1) = 1`, `d ≡ 2`, and `μ_cont = Measure.dirac 2`, normalizing `J_n(1_{{0}})` by
`(formalDeg 0 : ℝ)⁻¹` converges to `3`. -/
theorem exists_clopen_discretePacket_multiplicity_extraction :
    let F : Finset ℤ := {0, 1}
    let mult : ℤ → ℕ := fun k ↦ if k = 0 then 3 else 1
    let formalDeg : ℤ → ℝ≥0 := fun _ ↦ 2
    let μ_cont : Measure ℤ := Measure.dirac 2
    let μ : Measure ℤ := discretePacketMeasure F mult formalDeg + μ_cont
    ∃ J : ℕ → (ℤ → ℝ) →ₗ[ℝ] ℝ,
      IsSandwichDense (compactlySupportedToFun ℤ) μ ∧
      IsAsymptoticallyPositiveOn (compactlySupportedToFun ℤ) J (({(0 : ℤ)} : Set ℤ).indicator 1) ∧
      Tendsto (fun n ↦ (formalDeg 0 : ℝ)⁻¹ * J n (({(0 : ℤ)} : Set ℤ).indicator 1)) atTop
        (𝓝 3) := by
  dsimp only
  let F : Finset ℤ := {0, 1}
  let mult : ℤ → ℕ := fun k ↦ if k = 0 then 3 else 1
  let formalDeg : ℤ → ℝ≥0 := fun _ ↦ 2
  let μ_cont : Measure ℤ := Measure.dirac 2
  let μ : Measure ℤ := discretePacketMeasure F mult formalDeg + μ_cont
  have hint_all : ∀ g : ℤ → ℝ, Integrable g μ := fun g ↦ integrable_add_measure.mpr
    ⟨integrable_discretePacketMeasure F mult formalDeg g,
      integrable_dirac (by simp only [eNorm_lt_top])⟩
  let J₀ : (ℤ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ k, g k ∂μ
      map_add' := fun g₁ g₂ ↦ integral_add (hint_all g₁) (hint_all g₂)
      map_smul' := fun c g ↦ by
        simp only [Pi.smul_def, smul_eq_mul, integral_const_mul, RingHom.id_apply] }
  let J : ℕ → (ℤ → ℝ) →ₗ[ℝ] ℝ := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • J₀
  have hdense := isSandwichDense_cc_of_integrable fun φ : CompactlySupportedContinuousMap ℤ ℝ ↦
    hint_all φ
  have hpos := isAsymptoticallyPositiveOn_of_nonneg (compactlySupportedToFun ℤ)
    (J := J) (fun n h hh ↦ mul_nonneg (by positivity) (integral_nonneg hh))
    (({(0 : ℤ)} : Set ℤ).indicator 1)
  have hcont_null : μ_cont ({(0 : ℤ)} : Set ℤ) = 0 := by
    change (Measure.dirac (2 : ℤ)) ({(0 : ℤ)} : Set ℤ) = 0
    rw [Measure.dirac_apply' 2 (MeasurableSet.singleton 0),
      Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; omega)]
  have hc_lim : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := sauvageot_isolated_atom_multiplicity_extraction hdense (by simp [F])
    (isOpen_discrete ({(0 : ℤ)} : Set ℤ)) hcont_null (by simp [formalDeg]) hpos (fun f _ ↦ by
      have hfun : (fun n : ℕ ↦ J n (compactlySupportedToFun ℤ f)) =
          fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * ∫ k, compactlySupportedToFun ℤ f k ∂μ := rfl
      rw [hfun]; simpa only [one_mul] using hc_lim.mul tendsto_const_nhds)
  have hm0 : (mult 0 : ℝ) = 3 := by simp [mult]
  rw [hm0] at hlim
  exact ⟨J, hdense, hpos, hlim⟩

/-- **Multi-Stratum Continuity-Set Sharpness**: for `μ_fam = ![volume, Measure.dirac 0]` on
`Ω = [0, 1]`, `IsContinuitySet (μ_fam 0) Ω` holds, yet `Measure.sum μ_fam` fails `IsContinuitySet`
and no `C_c(ℝ, ℝ)` sandwich of `Ω.indicator 1` on `Measure.sum μ_fam` achieves `gap < 1`. -/
theorem not_isContinuitySet_sum_of_single_stratum_boundary_atom :
    let μ_fam : Fin 2 → Measure ℝ := ![volume, Measure.dirac 0]
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    IsContinuitySet (μ_fam 0) Ω ∧ ¬ IsContinuitySet (Measure.sum μ_fam) Ω ∧
      ¬ ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) (Measure.sum μ_fam)
          (Ω.indicator 1), s.gap < 1 := by
  dsimp only
  let μ_fam : Fin 2 → Measure ℝ := ![volume, Measure.dirac 0]
  let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
  have h0_cont : IsContinuitySet (μ_fam 0) Ω := by
    change IsContinuitySet (volume : Measure ℝ) Ω
    rw [isContinuitySet_iff, frontier_Icc zero_le_one]
    exact measure_union_null (s := {0}) (t := {1}) Real.volume_singleton Real.volume_singleton
  have h1_not_cont : ¬ IsContinuitySet (μ_fam 1) Ω := by
    rw [isContinuitySet_iff]
    change (Measure.dirac (0 : ℝ)) (frontier Ω) ≠ 0
    rw [not_exists_tight_sandwich_dirac_unitInterval.1]; exact one_ne_zero
  exact ⟨h0_cont, fun h ↦ h1_not_cont ((isContinuitySet_sum_iff.mp h) 1), fun ⟨s, hs_gap⟩ ↦
    not_exists_tight_sandwich_dirac_unitInterval.2
      ⟨s.toStratum 1, (s.gap_toStratum_le 1).trans_lt hs_gap⟩⟩

/-- **Sharpness of Openness in Single-Atom Multiplicity Extraction**: on `ℝ` with
`μ = Measure.dirac 0 + volume`, `{0}` is compact (`volume {0} = 0`) but not open; the sequence
`ν n = Measure.dirac (-(n + 1)⁻¹) + volume` converges to `μ` on all `φ ∈ C_c(ℝ, ℝ)`, yet
`(ν n).real {0} = 0` fails to converge to `μ.real {0} = 1`. -/
theorem not_isolated_atom_extraction_without_isOpen :
    let μ : Measure ℝ := Measure.dirac 0 + volume
    let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (-((1 : ℝ) / ((n : ℝ) + 1))) + volume
    IsCompact ({(0 : ℝ)} : Set ℝ) ∧
      (volume : Measure ℝ) ({(0 : ℝ)} : Set ℝ) = 0 ∧
      ¬ IsOpen ({(0 : ℝ)} : Set ℝ) ∧
      (∀ φ : CompactlySupportedContinuousMap ℝ ℝ,
        Tendsto (fun n ↦ ∫ x, compactlySupportedToFun ℝ φ x ∂(ν n)) atTop
          (𝓝 (∫ x, compactlySupportedToFun ℝ φ x ∂μ))) ∧
      ¬ Tendsto (fun n ↦ (ν n).real ({(0 : ℝ)} : Set ℝ)) atTop
          (𝓝 (μ.real ({(0 : ℝ)} : Set ℝ))) := by
  dsimp only
  let μ : Measure ℝ := Measure.dirac 0 + volume
  let ν : ℕ → Measure ℝ := fun n ↦ Measure.dirac (-((1 : ℝ) / ((n : ℝ) + 1))) + volume
  have hnot_open : ¬ IsOpen ({(0 : ℝ)} : Set ℝ) := fun hopen ↦ by
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
    have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith
    linarith [Set.mem_singleton_iff.mp (hball hmem)]
  refine ⟨isCompact_singleton, Real.volume_singleton, hnot_open, fun φ ↦ ?_, ?_⟩
  · have hφ_leb : Integrable (compactlySupportedToFun ℝ φ) (volume : Measure ℝ) :=
      φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hseq : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hfun : (fun n : ℕ ↦ ∫ x, compactlySupportedToFun ℝ φ x ∂(ν n)) =
        fun n : ℕ ↦ φ (-((1 : ℝ) / ((n : ℝ) + 1))) +
          ∫ x, compactlySupportedToFun ℝ φ x ∂(volume : Measure ℝ) := funext fun n ↦ by
      rw [integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top])) hφ_leb,
        integral_dirac]
      rfl
    rw [hfun, integral_add_measure (integrable_dirac (by simp only [eNorm_lt_top])) hφ_leb,
      integral_dirac]
    exact ((φ.toContinuousMap.continuous.tendsto 0).comp hseq).add tendsto_const_nhds
  · have hν_zero : (fun n : ℕ ↦ (ν n).real ({(0 : ℝ)} : Set ℝ)) = fun _ ↦ 0 := funext fun n ↦ by
      have hne : -((1 : ℝ) / ((n : ℝ) + 1)) ∉ ({(0 : ℝ)} : Set ℝ) := by
        rw [Set.mem_singleton_iff]
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        linarith
      rw [Measure.real, add_apply, Measure.dirac_apply' _ (MeasurableSet.singleton 0),
        Set.indicator_of_notMem hne, Real.volume_singleton, add_zero, ENNReal.toReal_zero]
    have hμ_one : μ.real ({(0 : ℝ)} : Set ℝ) = 1 := by
      rw [Measure.real, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
        Real.volume_singleton, add_zero, ENNReal.toReal_one]
    rw [hν_zero, hμ_one]
    intro hlim
    have heq : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at heq

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
