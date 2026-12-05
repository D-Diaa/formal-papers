module

public import PaperLib.Analysis.Calculus.SignedDigit.Arithmetic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find
import Mathlib.Data.Stream.Init
import Mathlib.Order.Filter.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Redundant Signed-Binary Stream Exact Real Representation and Online Arithmetic

This module develops the Wiedmer-Boehm-Escardó exact real representation over redundant
signed-binary digit streams `d : ℕ → {-1, 0, 1}` (`SignedDigitStream`) with evaluation map
`ρ(d) = ∑' n, d_n * 2^{-(n + 1)} ∈ [-1, 1]`, formalized under standard Lean axioms.

## Main results

1. **Signed-digit streams, Cantor compactness, and surjectivity**: `SignedDigitStream`,
   `signedDigitRealize`, `signedDigitUnitRealize`, Cantor compactness
   (`signedDigitTopology_compactSpace`), uniform convergence continuity
   (`continuous_evalSignedDigit_cantor`), and surjectivity onto `[-1, 1]` and `unitInterval`
   (`signedDigitRealize_surjective_unitInterval`).
2. **Baire ultrametric and Lipschitz continuity**: `signedDigitBaireDist` (`2⁻ⁿ`
   first-disagreement ultrametric), `signedDigitMetricSpace`, `CompactSpace`, `LipschitzWith 2`
   for `PaperLib.Real.evalSignedDigit`, `LipschitzWith 1` for `signedDigitUnitRealize`, and
   sharpness witness `lipschitzWith_evalSignedDigit_sharp`.
3. **Classical binary carry-propagation discontinuity**: `evalBinaryStream`, `binOneThird`,
   `binTwoThirds`, and impossibility of bounded-lookahead (`not_exists_boundedLookahead_binaryAvg`)
   or continuous (`not_exists_continuous_binaryAvg`) midpoint averaging on `{0, 1}` streams.
4. **Negation, half-shifts, and online lookahead-2 averaging**: `signedDigitNeg_involutive`,
   `signedDigitNeg_lipschitz`, `signedDigitHalfShift`, `signedDigitShiftOneHalf`,
   `coIAvgStream_boundedLookahead`, Baire `2`-Lipschitzness, and
   `signedDigit_midpointAverage_boundedLookahead_witness`.
5. **Online lookahead-3 multiplication and affine half-shifts**: `coIMulStep`, `coIMulStream`,
   `evalSignedDigit_coIMulStream`, `coIMulStream_boundedLookahead`, `signedDigit_mul_lipschitz`,
   `signedDigitAffineHalfShift`, and non-vacuity/sharpness witnesses.

All topological and metric structures on `PaperLib.Real.SignedDigit` and `SignedDigitStream` are
provided explicitly rather than registered as global instances.
-/

public section

namespace Data.StreamSeqSignedReal

open scoped Stream' Topology

/-! ### Section 1: Signed-Digit Streams, Cantor Product Compactness, and Surjectivity -/

/-- Infinite binary signed-digit streams over `{-1, 0, 1}`. -/
abbrev SignedDigitStream : Type := Stream' PaperLib.Real.SignedDigit

/-- Real number denoted by a binary signed-digit stream `d`, reusing
`PaperLib.Real.evalSignedDigit`. -/
@[expose] noncomputable def signedDigitRealize (d : SignedDigitStream) : ℝ :=
  PaperLib.Real.evalSignedDigit d

/-- Unapplied definitional equality for `signedDigitRealize`. -/
theorem signedDigitRealize_def : signedDigitRealize = PaperLib.Real.evalSignedDigit := rfl

/-- Fully applied unfolding identity for `signedDigitRealize`. -/
@[simp]
theorem signedDigitRealize_apply (d : SignedDigitStream) :
    signedDigitRealize d = PaperLib.Real.evalSignedDigit d := rfl

/-- Prepending the digit `1` maps every signed-digit stream into `unitInterval = [0, 1]`. -/
theorem signedDigitRealize_cons_one_mem_unitInterval (d : SignedDigitStream) :
    PaperLib.Real.evalSignedDigit (.one :: d) ∈ unitInterval := by
  rw [PaperLib.Real.evalSignedDigit_cons, PaperLib.Real.SignedDigit.toReal_one]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (PaperLib.Real.abs_evalSignedDigit_le_one d)
  exact ⟨by linarith, by linarith⟩

/-- Canonical realization of `SignedDigitStream` onto `unitInterval = [0, 1]` via
`d ↦ (1 + ρ(d)) / 2 = ρ(1 :: d)`. -/
@[expose] noncomputable def signedDigitUnitRealize (d : SignedDigitStream) : unitInterval :=
  ⟨PaperLib.Real.evalSignedDigit (.one :: d), signedDigitRealize_cons_one_mem_unitInterval d⟩

/-- Definitional expansion of `signedDigitUnitRealize`. -/
theorem signedDigitUnitRealize_def (d : SignedDigitStream) :
    signedDigitUnitRealize d =
      ⟨PaperLib.Real.evalSignedDigit (.one :: d), signedDigitRealize_cons_one_mem_unitInterval d⟩ :=
        rfl

/-- Unfolding the underlying real value of `signedDigitUnitRealize`. -/
@[simp]
theorem coe_signedDigitUnitRealize (d : SignedDigitStream) :
    (signedDigitUnitRealize d : ℝ) = (1 + PaperLib.Real.evalSignedDigit d) / 2 := by
  change PaperLib.Real.evalSignedDigit (.one :: d) = (1 + PaperLib.Real.evalSignedDigit d) / 2
  rw [PaperLib.Real.evalSignedDigit_cons, PaperLib.Real.SignedDigit.toReal_one]

/-- Explicit discrete topology on `PaperLib.Real.SignedDigit` (not a global instance). -/
@[expose, instance_reducible]
def signedDigitDiscreteTopology : TopologicalSpace PaperLib.Real.SignedDigit := ⊥

/-- Explicit Cantor product topology on `SignedDigitStream` induced from discrete
`PaperLib.Real.SignedDigit` (not a global instance). -/
@[expose, instance_reducible]
def signedDigitTopology : TopologicalSpace SignedDigitStream :=
  @Pi.topologicalSpace ℕ (fun _ ↦ PaperLib.Real.SignedDigit) (fun _ ↦ signedDigitDiscreteTopology)

/-- Under the Cantor product topology, `SignedDigitStream` is compact by Tychonoff's theorem. -/
theorem signedDigitTopology_compactSpace :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    CompactSpace SignedDigitStream := by
  let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
  have _ : CompactSpace PaperLib.Real.SignedDigit := Finite.compactSpace
  change CompactSpace (∀ _ : ℕ, PaperLib.Real.SignedDigit)
  exact Pi.compactSpace

/-- Coordinate evaluation `d ↦ d n` is continuous under the Cantor product topology. -/
theorem continuous_signedDigitStream_eval (n : ℕ) :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
    Continuous (fun d : SignedDigitStream ↦ d n) := by
  let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
  exact continuous_apply n

/-- Every finite prefix sum `d ↦ PaperLib.Real.partialSumSignedDigit d n` is continuous with
respect to `signedDigitTopology`. -/
theorem continuous_partialSumSignedDigit (n : ℕ) :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous (fun d : SignedDigitStream ↦ PaperLib.Real.partialSumSignedDigit d n) := by
  let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
  let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
  have _ : DiscreteTopology PaperLib.Real.SignedDigit :=
    discreteTopology_bot PaperLib.Real.SignedDigit
  have hterm (i : ℕ) :
      Continuous (fun d : SignedDigitStream ↦ PaperLib.Real.evalSignedDigitTerm d i) :=
    Continuous.comp
      (g := fun a : PaperLib.Real.SignedDigit ↦ a.toReal * (2 : ℝ) ^ (-((i : ℤ) + 1)))
      continuous_of_discreteTopology (continuous_signedDigitStream_eval i)
  induction n with
  | zero => simp only [PaperLib.Real.partialSumSignedDigit_zero]; exact continuous_const
  | succ n ih =>
    simp only [PaperLib.Real.partialSumSignedDigit_succ]
    exact Continuous.add ih (hterm n)

/-- The partial sums `PaperLib.Real.partialSumSignedDigit · n` converge uniformly on
`SignedDigitStream` to `PaperLib.Real.evalSignedDigit`. -/
theorem tendstoUniformly_partialSumSignedDigit :
    TendstoUniformly (fun n (d : SignedDigitStream) ↦ PaperLib.Real.partialSumSignedDigit d n)
      PaperLib.Real.evalSignedDigit Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε; rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))) ε hε
  refine ⟨N, fun n hn d ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hpow_eq : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ)⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hpow_eq ▸ PaperLib.Real.abs_evalSignedDigit_sub_partialSum_le d n) h1

/-- `PaperLib.Real.evalSignedDigit` is continuous with respect to the Cantor product topology
`signedDigitTopology`. -/
theorem continuous_evalSignedDigit_cantor :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous (PaperLib.Real.evalSignedDigit : SignedDigitStream → ℝ) := by
  let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
  exact tendstoUniformly_partialSumSignedDigit.continuous
    (Filter.Eventually.frequently (Filter.Eventually.of_forall continuous_partialSumSignedDigit))

/-- `signedDigitUnitRealize` is continuous with respect to the Cantor product topology. -/
theorem continuous_signedDigitUnitRealize_cantor :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous signedDigitUnitRealize := by
  let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
  let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
  refine Continuous.subtype_mk (continuous_evalSignedDigit_cantor.comp (continuous_pi fun k ↦ ?_)) _
  cases k with
  | zero => exact continuous_const
  | succ m => exact continuous_signedDigitStream_eval m

/-- The image of `SignedDigitStream` under `PaperLib.Real.evalSignedDigit` is exactly
`Set.Icc (-1) 1`. -/
theorem range_evalSignedDigit_eq_Icc :
    Set.range (PaperLib.Real.evalSignedDigit : SignedDigitStream → ℝ) = Set.Icc (-1 : ℝ) 1 := by
  ext x
  refine ⟨by rintro ⟨d, rfl⟩; exact abs_le.mp (PaperLib.Real.abs_evalSignedDigit_le_one d),
    fun hx ↦ ?_⟩
  exact PaperLib.Real.mem_coI_iff_exists_evalSignedDigit.mp
    (PaperLib.Real.mem_coI_iff.mpr (abs_le.mpr hx))

/-- Surjectivity theorem: `PaperLib.Real.evalSignedDigit` maps `SignedDigitStream` onto `[-1, 1]`,
`signedDigitUnitRealize` maps `SignedDigitStream` surjectively onto `unitInterval`, and every
point of `unitInterval` is realized directly by a signed-digit stream. -/
theorem signedDigitRealize_surjective_unitInterval :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ d : SignedDigitStream, PaperLib.Real.evalSignedDigit d = x) ∧
      Function.Surjective signedDigitUnitRealize ∧
      (∀ x : unitInterval, ∃ d : SignedDigitStream, PaperLib.Real.evalSignedDigit d = (x : ℝ)) := by
  have hIcc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ d : SignedDigitStream, PaperLib.Real.evalSignedDigit d =
    x := by
    intro x hx; rw [← range_evalSignedDigit_eq_Icc] at hx; exact hx
  refine ⟨hIcc, fun x ↦ ?_,
    fun x ↦ hIcc x ⟨by linarith [unitInterval.nonneg x], unitInterval.le_one x⟩⟩
  obtain ⟨d, hd⟩ := hIcc (2 * (x : ℝ) - 1)
    ⟨by linarith [unitInterval.nonneg x], by linarith [unitInterval.le_one x]⟩
  refine ⟨d, Subtype.ext ?_⟩
  rw [coe_signedDigitUnitRealize, hd]; ring

/-! ### Section 2: First-Disagreement Baire Ultrametric and Lipschitz Continuity -/

/-- Any two distinct signed-digit streams disagree at some index. -/
theorem exists_ne_of_ne_signedDigitStream {d₁ d₂ : SignedDigitStream} (h : d₁ ≠ d₂) :
    ∃ n : ℕ, d₁ n ≠ d₂ n := by
  by_contra hall; push Not at hall; exact h (Stream'.ext hall)

private lemma inv_two_pos : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num

private lemma inv_two_lt_one : (2 : ℝ)⁻¹ < (1 : ℝ) := by norm_num

private lemma inv_two_pow_pos (n : ℕ) : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := pow_pos inv_two_pos n

private lemma inv_two_pow_le_iff {m n : ℕ} : ((2 : ℝ)⁻¹) ^ m ≤ ((2 : ℝ)⁻¹) ^ n ↔ n ≤ m :=
  pow_le_pow_iff_right_of_lt_one₀ inv_two_pos inv_two_lt_one

private lemma inv_two_pow_lt_iff {m n : ℕ} : ((2 : ℝ)⁻¹) ^ m < ((2 : ℝ)⁻¹) ^ n ↔ n < m :=
  pow_lt_pow_iff_right_of_lt_one₀ inv_two_pos inv_two_lt_one

private noncomputable def firstDiffIdx (d₁ d₂ : SignedDigitStream) (h : d₁ ≠ d₂) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_ne_of_ne_signedDigitStream h)

private lemma firstDiffIdx_spec {d₁ d₂ : SignedDigitStream} (h : d₁ ≠ d₂) :
    d₁ (firstDiffIdx d₁ d₂ h) ≠ d₂ (firstDiffIdx d₁ d₂ h) := by
  classical
  exact @Nat.find_spec _ (Classical.decPred _) (exists_ne_of_ne_signedDigitStream h)

private lemma firstDiffIdx_min {d₁ d₂ : SignedDigitStream} (h : d₁ ≠ d₂) {k : ℕ}
    (hk : k < firstDiffIdx d₁ d₂ h) : d₁ k = d₂ k := by
  classical
  by_contra hne
  exact @Nat.find_min _ (Classical.decPred _) (exists_ne_of_ne_signedDigitStream h) k hk hne

/-- First-disagreement `2⁻ⁿ` Baire ultrametric distance on `SignedDigitStream`. -/
noncomputable def signedDigitBaireDist (d₁ d₂ : SignedDigitStream) : ℝ :=
  @dite ℝ (d₁ = d₂) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun h ↦ ((2 : ℝ)⁻¹) ^ (firstDiffIdx d₁ d₂ h))

private lemma signedDigitBaireDist_of_ne {d₁ d₂ : SignedDigitStream} (h : d₁ ≠ d₂) :
    signedDigitBaireDist d₁ d₂ = ((2 : ℝ)⁻¹) ^ (firstDiffIdx d₁ d₂ h) := by
  classical
  unfold signedDigitBaireDist; exact dite_eq_right h

/-- Self-distance in the Baire ultrametric is `0`. -/
@[simp]
theorem signedDigitBaireDist_self (d : SignedDigitStream) : signedDigitBaireDist d d = 0 := by
  classical
  simp [signedDigitBaireDist]

/-- `signedDigitBaireDist` is always nonnegative. -/
theorem signedDigitBaireDist_nonneg (d₁ d₂ : SignedDigitStream) :
    0 ≤ signedDigitBaireDist d₁ d₂ := by
  by_cases h : d₁ = d₂
  · subst h; simp
  · rw [signedDigitBaireDist_of_ne h]; exact le_of_lt (inv_two_pow_pos _)

/-- Definiteness of `signedDigitBaireDist`: distance is `0` iff the streams are equal. -/
@[simp]
theorem signedDigitBaireDist_eq_zero {d₁ d₂ : SignedDigitStream} :
    signedDigitBaireDist d₁ d₂ = 0 ↔ d₁ = d₂ := by
  classical
  unfold signedDigitBaireDist; split_ifs with h <;> simp [h]

/-- Symmetry of `signedDigitBaireDist`. -/
theorem signedDigitBaireDist_comm (d₁ d₂ : SignedDigitStream) :
    signedDigitBaireDist d₁ d₂ = signedDigitBaireDist d₂ d₁ := by
  classical
  by_cases h : d₁ = d₂
  · subst h; simp
  · have h' : d₂ ≠ d₁ := Ne.symm h
    rw [signedDigitBaireDist_of_ne h, signedDigitBaireDist_of_ne h']
    congr 1
    exact @Nat.find_congr' _ _ (Classical.decPred _) (Classical.decPred _)
      (exists_ne_of_ne_signedDigitStream h) (exists_ne_of_ne_signedDigitStream h')
      (fun {_} ↦ ne_comm)

/-- Distance `≤ 2⁻ⁿ` holds iff the two streams agree on all indices `< n`. -/
theorem signedDigitBaireDist_le_pow_iff (d₁ d₂ : SignedDigitStream) (n : ℕ) :
    signedDigitBaireDist d₁ d₂ ≤ ((2 : ℝ)⁻¹) ^ n ↔ ∀ k < n, d₁ k = d₂ k := by
  by_cases h : d₁ = d₂
  · subst h; simp
  · rw [signedDigitBaireDist_of_ne h, inv_two_pow_le_iff]
    refine ⟨fun hle k hk ↦ firstDiffIdx_min h (lt_of_lt_of_le hk hle), fun hall ↦ ?_⟩
    by_contra hlt; push Not at hlt; exact firstDiffIdx_spec h (hall _ hlt)

/-- Distance `< 2⁻ⁿ` holds iff the two streams agree on all indices `≤ n`. -/
theorem signedDigitBaireDist_lt_pow_iff (d₁ d₂ : SignedDigitStream) (n : ℕ) :
    signedDigitBaireDist d₁ d₂ < ((2 : ℝ)⁻¹) ^ n ↔ ∀ k ≤ n, d₁ k = d₂ k := by
  by_cases h : d₁ = d₂
  · subst h; simp
  · rw [signedDigitBaireDist_of_ne h, inv_two_pow_lt_iff]
    refine ⟨fun hlt k hk ↦ firstDiffIdx_min h (lt_of_le_of_lt hk hlt), fun hall ↦ ?_⟩
    by_contra hle; push Not at hle; exact firstDiffIdx_spec h (hall _ hle)

/-- Every pair of signed-digit streams has Baire distance at most `1`. -/
theorem signedDigitBaireDist_le_one (d₁ d₂ : SignedDigitStream) :
    signedDigitBaireDist d₁ d₂ ≤ 1 := by
  simpa using
    (signedDigitBaireDist_le_pow_iff d₁ d₂ 0).mpr (fun k hk ↦ absurd hk (Nat.not_lt_zero k))

/-- Strong ultrametric inequality for `signedDigitBaireDist`. -/
theorem signedDigitBaireDist_triangle_max (d₁ d₂ d₃ : SignedDigitStream) :
    signedDigitBaireDist d₁ d₃ ≤
      max (signedDigitBaireDist d₁ d₂) (signedDigitBaireDist d₂ d₃) := by
  by_cases h13 : d₁ = d₃
  · subst h13; rw [signedDigitBaireDist_self]
    exact le_max_of_le_left (signedDigitBaireDist_nonneg _ _)
  by_cases h12 : d₁ = d₂
  · subst h12; rw [signedDigitBaireDist_self, max_eq_right (signedDigitBaireDist_nonneg _ _)]
  by_cases h23 : d₂ = d₃
  · subst h23; rw [signedDigitBaireDist_self, max_eq_left (signedDigitBaireDist_nonneg _ _)]
  have hle : signedDigitBaireDist d₁ d₃ ≤
      ((2 : ℝ)⁻¹) ^ (min (firstDiffIdx d₁ d₂ h12) (firstDiffIdx d₂ d₃ h23)) :=
    (signedDigitBaireDist_le_pow_iff d₁ d₃ _).mpr fun k hk ↦
      (firstDiffIdx_min h12 (lt_of_lt_of_le hk (min_le_left _ _))).trans
        (firstDiffIdx_min h23 (lt_of_lt_of_le hk (min_le_right _ _)))
  rw [signedDigitBaireDist_of_ne h12, signedDigitBaireDist_of_ne h23]
  rcases le_total (firstDiffIdx d₁ d₂ h12) (firstDiffIdx d₂ d₃ h23) with hm | hm
  · rw [min_eq_left hm] at hle; exact le_trans hle (le_max_left _ _)
  · rw [min_eq_right hm] at hle; exact le_trans hle (le_max_right _ _)

/-- Triangle inequality for `signedDigitBaireDist`. -/
theorem signedDigitBaireDist_triangle (d₁ d₂ d₃ : SignedDigitStream) :
    signedDigitBaireDist d₁ d₃ ≤ signedDigitBaireDist d₁ d₂ + signedDigitBaireDist d₂ d₃ :=
  le_trans (signedDigitBaireDist_triangle_max d₁ d₂ d₃)
    (max_le (le_add_of_nonneg_right (signedDigitBaireDist_nonneg d₂ d₃))
      (le_add_of_nonneg_left (signedDigitBaireDist_nonneg d₁ d₂)))

/-- Explicit Baire `MetricSpace` structure on `SignedDigitStream` (not a global instance). -/
@[expose, instance_reducible]
noncomputable def signedDigitMetricSpace : MetricSpace SignedDigitStream where
  dist := signedDigitBaireDist
  dist_self := signedDigitBaireDist_self
  dist_comm := signedDigitBaireDist_comm
  dist_triangle := signedDigitBaireDist_triangle
  eq_of_dist_eq_zero := signedDigitBaireDist_eq_zero.mp

/-- Unfolding `dist` under `signedDigitMetricSpace`. -/
theorem signedDigitMetricSpace_dist (d₁ d₂ : SignedDigitStream) :
    (let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace; dist d₁ d₂) =
      signedDigitBaireDist d₁ d₂ := rfl

private lemma mem_nhds_pi_discrete {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {d : ∀ _ : ℕ, α} {s : Set (∀ _ : ℕ, α)} :
    s ∈ 𝓝 d ↔ ∃ I : Set ℕ, I.Finite ∧ ∀ d', (∀ k ∈ I, d' k = d k) → d' ∈ s := by
  rw [nhds_pi]; simp_rw [nhds_discrete]; exact Filter.mem_pi_pure

private lemma mem_nhds_stream_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {d : Stream' α} {s : Set (Stream' α)} :
    let _ : TopologicalSpace (Stream' α) :=
      @Pi.topologicalSpace ℕ (fun _ ↦ α) (fun _ ↦ inferInstance)
    s ∈ 𝓝 d ↔ ∃ I : Set ℕ, I.Finite ∧ ∀ d' : Stream' α, (∀ k ∈ I, d' k = d k) → d' ∈ s :=
  @mem_nhds_pi_discrete α _ _ d s

/-- The topology induced by `signedDigitMetricSpace` coincides with the Cantor product topology
`signedDigitTopology`. -/
theorem signedDigitMetricSpace_toTopologicalSpace_eq :
    signedDigitMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      signedDigitTopology := by
  refine TopologicalSpace.ext_iff_nhds.mpr fun d ↦ ?_
  ext s
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  have hmetric :
      s ∈ @nhds SignedDigitStream
          signedDigitMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace d ↔
        ∃ ε > 0, ∀ d', signedDigitBaireDist d d' < ε → d' ∈ s := by
    rw [Metric.mem_nhds_iff]
    simp only [Set.subset_def, Metric.mem_ball, signedDigitMetricSpace_dist,
      signedDigitBaireDist_comm]
  have hprod :
      s ∈ @nhds SignedDigitStream signedDigitTopology d ↔
        ∃ I : Set ℕ, I.Finite ∧ ∀ d', (∀ k ∈ I, d' k = d k) → d' ∈ s := by
    let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
    have _ : DiscreteTopology PaperLib.Real.SignedDigit :=
      discreteTopology_bot PaperLib.Real.SignedDigit
    exact mem_nhds_stream_iff
  rw [hmetric, hprod]
  refine ⟨fun ⟨ε, hε, hs⟩ ↦ ?_, fun ⟨I, hI, hs⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε inv_two_lt_one
    refine ⟨Finset.range (n + 1), Finset.finite_toSet _, fun d' hd' ↦ hs d' (lt_trans ?_ hn)⟩
    exact (signedDigitBaireDist_lt_pow_iff d d' n).mpr
      fun k hk ↦ (hd' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).symm
  · refine ⟨((2 : ℝ)⁻¹) ^ (hI.toFinset.sup id), inv_two_pow_pos _, fun d' hd' ↦ hs d' ?_⟩
    have hagree := (signedDigitBaireDist_lt_pow_iff d d' _).mp hd'
    exact fun k hk ↦ (hagree k (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hk))).symm

/-- `SignedDigitStream` is compact under the Baire ultrametric `signedDigitMetricSpace`. -/
theorem signedDigitMetricSpace_compactSpace :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    CompactSpace SignedDigitStream := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  change @CompactSpace SignedDigitStream
    signedDigitMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rw [signedDigitMetricSpace_toTopologicalSpace_eq]
  exact signedDigitTopology_compactSpace

/-- Prefix agreement bound: if `d₁` and `d₂` agree on all indices `< n`, then
`|ρ(d₁) - ρ(d₂)| ≤ 2 * 2^{-n}`. -/
theorem abs_evalSignedDigit_sub_le_of_prefix_eq {d₁ d₂ : SignedDigitStream} {n : ℕ}
    (h : ∀ k < n, d₁ k = d₂ k) :
    |PaperLib.Real.evalSignedDigit d₁ - PaperLib.Real.evalSignedDigit d₂| ≤
      2 * ((2 : ℝ)⁻¹) ^ n := by
  have hsum : PaperLib.Real.partialSumSignedDigit d₁ n =
    PaperLib.Real.partialSumSignedDigit d₂ n := by
    simp only [PaperLib.Real.partialSumSignedDigit_def, PaperLib.Real.evalSignedDigitTerm_def]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Stream'.get, h k (Finset.mem_range.mp hk)]; rfl
  rw [PaperLib.Real.evalSignedDigit_eq_partialSum_add d₁ n,
    PaperLib.Real.evalSignedDigit_eq_partialSum_add d₂ n,
    hsum, show PaperLib.Real.partialSumSignedDigit d₂ n +
        (2 : ℝ) ^ (-(n : ℤ)) * PaperLib.Real.evalSignedDigit (d₁.drop n) -
      (PaperLib.Real.partialSumSignedDigit d₂ n +
        (2 : ℝ) ^ (-(n : ℤ)) * PaperLib.Real.evalSignedDigit (d₂.drop n)) =
      (2 : ℝ) ^ (-(n : ℤ)) *
        (PaperLib.Real.evalSignedDigit (d₁.drop n) -
          PaperLib.Real.evalSignedDigit (d₂.drop n)) by ring,
    abs_mul, abs_of_nonneg (zpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _),
    show (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ)⁻¹) ^ n by rw [zpow_neg, zpow_natCast, inv_pow], mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
    linarith [PaperLib.Real.abs_evalSignedDigit_le_one (d₁.drop n),
      PaperLib.Real.abs_evalSignedDigit_le_one (d₂.drop n)])) (le_of_lt (inv_two_pow_pos n))

/-- `PaperLib.Real.evalSignedDigit` is `2`-Lipschitz with respect to the Baire ultrametric. -/
theorem lipschitzWith_evalSignedDigit :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    LipschitzWith 2 (PaperLib.Real.evalSignedDigit : SignedDigitStream → ℝ) := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  rw [lipschitzWith_iff_dist_le_mul]
  intro d₁ d₂
  rw [Real.dist_eq, signedDigitMetricSpace_dist]
  by_cases h : d₁ = d₂
  · subst h; simp
  · simpa [signedDigitBaireDist_of_ne h] using
      abs_evalSignedDigit_sub_le_of_prefix_eq fun _ hk ↦ firstDiffIdx_min h hk

/-- `signedDigitUnitRealize` is `1`-Lipschitz with respect to the Baire ultrametric. -/
theorem lipschitzWith_signedDigitUnitRealize :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    LipschitzWith 1 signedDigitUnitRealize := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  rw [lipschitzWith_iff_dist_le_mul]; intro d₁ d₂
  change |((signedDigitUnitRealize d₁ : ℝ) - (signedDigitUnitRealize d₂ : ℝ))| ≤
    (1 : ℝ) * signedDigitBaireDist d₁ d₂
  rw [coe_signedDigitUnitRealize, coe_signedDigitUnitRealize, one_mul,
    show (1 + PaperLib.Real.evalSignedDigit d₁) / 2 - (1 + PaperLib.Real.evalSignedDigit d₂) / 2 =
      (PaperLib.Real.evalSignedDigit d₁ - PaperLib.Real.evalSignedDigit d₂) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlip := lipschitzWith_evalSignedDigit.dist_le_mul_of_le (le_refl (dist d₁ d₂))
  rw [Real.dist_eq, signedDigitMetricSpace_dist] at hlip
  norm_num at hlip; linarith

/-- Sharpness witness for `lipschitzWith_evalSignedDigit`: the constant `2` cannot be lowered. -/
theorem lipschitzWith_evalSignedDigit_sharp :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    ∃ d₁ d₂ : SignedDigitStream,
      d₁ ≠ d₂ ∧ |PaperLib.Real.evalSignedDigit d₁ - PaperLib.Real.evalSignedDigit d₂| =
        2 * dist d₁ d₂ := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  have h01 : PaperLib.Real.coIOneStream 0 ≠ PaperLib.Real.coINegOneStream 0 := by
    rw [show PaperLib.Real.coIOneStream 0 = .one from PaperLib.Real.head_coIOneStream,
      show PaperLib.Real.coINegOneStream 0 =
        .negOne from PaperLib.Real.head_coINegOneStream]; decide
  refine ⟨PaperLib.Real.coIOneStream, PaperLib.Real.coINegOneStream, fun h ↦ h01 (congrFun h 0), ?_⟩
  have hdist : dist PaperLib.Real.coIOneStream PaperLib.Real.coINegOneStream = 1 := by
    rw [signedDigitMetricSpace_dist]
    refine le_antisymm (signedDigitBaireDist_le_one _ _) ?_
    by_contra hlt; push Not at hlt
    exact h01 ((signedDigitBaireDist_lt_pow_iff _ _ 0).mp (by simpa using hlt) 0 (le_refl 0))
  rw [hdist, PaperLib.Real.evalSignedDigit_coIOneStream,
    PaperLib.Real.evalSignedDigit_coINegOneStream]; norm_num

/-! ### Section 3: Classical Binary Carry-Propagation Discontinuity -/

/-- The `n`-th dyadic summand `b_n * 2^{-(n + 1)}` of a classical `{0, 1}` binary stream. -/
@[expose] noncomputable def evalBinaryStreamTerm (b : Stream' Bool) (n : ℕ) : ℝ :=
  (if b n then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((n : ℤ) + 1))

/-- Definitional expansion of `evalBinaryStreamTerm`. -/
theorem evalBinaryStreamTerm_def (b : Stream' Bool) (n : ℕ) :
    evalBinaryStreamTerm b n = (if b n then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((n : ℤ) + 1)) := rfl

private theorem evalBinaryStreamTerm_nonneg (b : Stream' Bool) (n : ℕ) :
    0 ≤ evalBinaryStreamTerm b n := by
  rw [evalBinaryStreamTerm_def]; split_ifs <;> positivity

private theorem abs_evalBinaryStreamTerm_le (b : Stream' Bool) (n : ℕ) :
    |evalBinaryStreamTerm b n| ≤ (1 : ℝ) / 2 / 2 ^ n := by
  have hpow : (2 : ℝ) ^ (-((n : ℤ) + 1)) = (1 : ℝ) / 2 / 2 ^ n := by
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_neg,
      zpow_one, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  rw [evalBinaryStreamTerm_def, abs_mul,
    abs_of_nonneg (zpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _), hpow]
  exact mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2 / 2 ^ n)
    (by split_ifs <;> norm_num)

/-- Every classical `{0, 1}` binary stream has a summable series of dyadic terms. -/
theorem summable_evalBinaryStream (b : Stream' Bool) : Summable (evalBinaryStreamTerm b) :=
  Summable.of_norm_bounded (summable_geometric_two' 1) fun n ↦
    (Real.norm_eq_abs _).symm ▸ abs_evalBinaryStreamTerm_le b n

/-- Real number in `[0, 1]` denoted by a classical binary stream `b : Stream' Bool`. -/
@[expose] noncomputable def evalBinaryStream (b : Stream' Bool) : ℝ :=
  ∑' n : ℕ, evalBinaryStreamTerm b n

/-- Definitional expansion of `evalBinaryStream`. -/
theorem evalBinaryStream_def (b : Stream' Bool) :
    evalBinaryStream b = ∑' n : ℕ, evalBinaryStreamTerm b n := rfl

private theorem evalBinaryStreamTerm_succ (b : Stream' Bool) (n : ℕ) :
    evalBinaryStreamTerm b (n + 1) = evalBinaryStreamTerm b.tail n / 2 := by
  simp only [evalBinaryStreamTerm_def]
  have hpow : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 1)) = (2 : ℝ) ^ (-((n : ℤ) + 1)) / 2 := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [div_eq_mul_inv]
  rw [show b (n + 1) = b.tail n from rfl, hpow, mul_div_assoc]

/-- Head-tail recurrence for `evalBinaryStream`. -/
theorem evalBinaryStream_tail (b : Stream' Bool) :
    evalBinaryStream b = ((if b 0 then (1 : ℝ) else 0) + evalBinaryStream b.tail) / 2 := by
  rw [evalBinaryStream_def, (summable_evalBinaryStream b).tsum_eq_zero_add]
  have h0 : evalBinaryStreamTerm b 0 = (if b 0 then (1 : ℝ) else 0) / 2 := by
    simp [evalBinaryStreamTerm_def, div_eq_mul_inv]
  have htail : (∑' n : ℕ, evalBinaryStreamTerm b (n + 1)) = evalBinaryStream b.tail / 2 := by
    simp_rw [evalBinaryStreamTerm_succ, div_eq_mul_inv,
      (summable_evalBinaryStream b.tail).tsum_mul_right, evalBinaryStream_def]
  rw [h0, htail, add_div]

/-- Cons equation for `evalBinaryStream`. -/
@[simp]
theorem evalBinaryStream_cons (a : Bool) (b : Stream' Bool) :
    evalBinaryStream (a :: b) = ((if a then (1 : ℝ) else 0) + evalBinaryStream b) / 2 := by
  simpa [show (a :: b) 0 = a from rfl, show (a :: b).tail = b from rfl] using
    evalBinaryStream_tail (a :: b)

/-- The all-`false` binary stream evaluates to `0`. -/
@[simp]
theorem evalBinaryStream_const_false : evalBinaryStream (Stream'.const false) = 0 := by
  have h := evalBinaryStream_tail (Stream'.const false)
  rw [show Stream'.const false 0 = false from rfl,
    show (Stream'.const false).tail = Stream'.const false from rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h; linarith

/-- The all-`true` binary stream evaluates to `1`. -/
@[simp]
theorem evalBinaryStream_const_true : evalBinaryStream (Stream'.const true) = 1 := by
  have h := evalBinaryStream_tail (Stream'.const true)
  rw [show Stream'.const true 0 = true from rfl,
    show (Stream'.const true).tail = Stream'.const true from rfl] at h
  simp only [↓reduceIte] at h; linarith

/-- Every classical binary stream evaluates into `unitInterval = [0, 1]`. -/
theorem evalBinaryStream_mem_unitInterval (b : Stream' Bool) :
    evalBinaryStream b ∈ unitInterval := by
  have hnonneg : 0 ≤ evalBinaryStream b := tsum_nonneg (evalBinaryStreamTerm_nonneg b)
  have hnorm : ‖evalBinaryStream b‖ ≤ 1 := by
    rw [evalBinaryStream_def]
    exact tsum_of_norm_bounded (hasSum_geometric_two' 1) fun n ↦
      (Real.norm_eq_abs _).symm ▸ abs_evalBinaryStreamTerm_le b n
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnorm
  exact ⟨hnonneg, hnorm⟩

/-- Half-interval dichotomy determined by bit `0` of a classical binary stream. -/
theorem evalBinaryStream_half_bounds (b : Stream' Bool) :
    (b 0 = true → 1 / 2 ≤ evalBinaryStream b) ∧
      (b 0 = false → evalBinaryStream b ≤ 1 / 2) := by
  have hmem := evalBinaryStream_mem_unitInterval b.tail
  have htail := evalBinaryStream_tail b
  exact ⟨fun hb0 ↦ by rw [htail, hb0]; simp only [↓reduceIte]; linarith [hmem.1],
    fun hb0 ↦ by rw [htail, hb0]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hmem.2]⟩

/-- Alternating binary expansion `0.010101..._2` representing `1 / 3`. -/
@[expose] def binOneThird : Stream' Bool := fun n ↦ decide (n % 2 = 1)

/-- Definitional expansion of `binOneThird`. -/
theorem binOneThird_def : binOneThird = fun n ↦ decide (n % 2 = 1) := rfl

/-- Coordinate unfolding of `binOneThird`. -/
@[simp]
theorem binOneThird_apply (n : ℕ) : binOneThird n = decide (n % 2 = 1) := rfl

/-- Alternating binary expansion `0.101010..._2` representing `2 / 3`. -/
@[expose] def binTwoThirds : Stream' Bool := fun n ↦ decide (n % 2 = 0)

/-- Definitional expansion of `binTwoThirds`. -/
theorem binTwoThirds_def : binTwoThirds = fun n ↦ decide (n % 2 = 0) := rfl

/-- Coordinate unfolding of `binTwoThirds`. -/
@[simp]
theorem binTwoThirds_apply (n : ℕ) : binTwoThirds n = decide (n % 2 = 0) := rfl

private theorem binOneThird_unfold : binOneThird = false :: true :: binOneThird := by
  ext n; rcases n with _ | _ | k <;>
    first | rfl | (change binOneThird (k + 2) = binOneThird k; simp [binOneThird_apply])

private theorem binTwoThirds_unfold : binTwoThirds = true :: false :: binTwoThirds := by
  ext n; rcases n with _ | _ | k <;>
    first | rfl | (change binTwoThirds (k + 2) = binTwoThirds k; simp [binTwoThirds_apply])

/-- `binOneThird` evaluates to `1 / 3`. -/
@[simp]
theorem evalBinaryStream_binOneThird : evalBinaryStream binOneThird = 1 / 3 := by
  have h := congrArg evalBinaryStream binOneThird_unfold
  simp only [evalBinaryStream_cons, ↓reduceIte, Bool.false_eq_true] at h; linarith

/-- `binTwoThirds` evaluates to `2 / 3`. -/
@[simp]
theorem evalBinaryStream_binTwoThirds : evalBinaryStream binTwoThirds = 2 / 3 := by
  have h := congrArg evalBinaryStream binTwoThirds_unfold
  simp only [evalBinaryStream_cons, ↓reduceIte, Bool.false_eq_true] at h; linarith

private lemma evalBinaryStreamTerm_le_of_imp {b₁ b₂ : Stream' Bool}
    (hle : ∀ k, b₁ k = true → b₂ k = true) (n : ℕ) :
    evalBinaryStreamTerm b₁ n ≤ evalBinaryStreamTerm b₂ n := by
  rw [evalBinaryStreamTerm_def, evalBinaryStreamTerm_def]
  by_cases hn : b₁ n = true
  · rw [hn, hle n hn]
  · simp only [Bool.eq_false_iff.mpr hn, Bool.false_eq_true, ↓reduceIte, zero_mul]
    split_ifs <;> positivity

private lemma evalBinaryStream_le_of_imp {b₁ b₂ : Stream' Bool}
    (hle : ∀ k, b₁ k = true → b₂ k = true) : evalBinaryStream b₁ ≤ evalBinaryStream b₂ :=
  (summable_evalBinaryStream b₁).tsum_le_tsum (evalBinaryStreamTerm_le_of_imp hle)
    (summable_evalBinaryStream b₂)

private lemma evalBinaryStream_lt_of_imp {b₁ b₂ : Stream' Bool}
    (hle : ∀ k, b₁ k = true → b₂ k = true) (m : ℕ) (hm1 : b₁ m = false) (hm2 : b₂ m = true) :
    evalBinaryStream b₁ < evalBinaryStream b₂ := by
  refine (summable_evalBinaryStream b₁).tsum_lt_tsum (i := m)
    (evalBinaryStreamTerm_le_of_imp hle) ?_ (summable_evalBinaryStream b₂)
  rw [evalBinaryStreamTerm_def, evalBinaryStreamTerm_def, hm1, hm2]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul]; exact zpow_pos (by norm_num) _

/-- Binary carry-propagation impossibility theorem: no midpoint averaging algorithm on non-redundant
`{0, 1}` binary streams can decide bit `0` of `(1/3 + 2/3) / 2 = 1/2` by inspecting only finitely
many prefix digits of `(binOneThird, binTwoThirds)`. -/
theorem not_exists_boundedLookahead_binaryAvg :
    ¬ ∃ avgBin : Stream' Bool → Stream' Bool → Stream' Bool,
      (∀ u v, evalBinaryStream (avgBin u v) =
        (evalBinaryStream u + evalBinaryStream v) / 2) ∧
      (∃ N : ℕ, ∀ u v, (∀ k < N, u k = binOneThird k ∧ v k = binTwoThirds k) →
        avgBin u v 0 = avgBin binOneThird binTwoThirds 0) := by
  rintro ⟨avgBin, heval, N, hlook⟩
  cases hbit : avgBin binOneThird binTwoThirds 0 with
  | true =>
    let uLo : Stream' Bool := fun k ↦ if k < N then binOneThird k else false
    let vLo : Stream' Bool := fun k ↦ if k < N then binTwoThirds k else false
    have hpref : ∀ k < N, uLo k = binOneThird k ∧ vLo k = binTwoThirds k :=
      fun k hk ↦ ⟨by simp [uLo, hk], by simp [vLo, hk]⟩
    have hu_lt : evalBinaryStream uLo < evalBinaryStream binOneThird := by
      refine evalBinaryStream_lt_of_imp (fun k hk ↦ ?_) (if N % 2 = 1 then N else N + 1) ?_ ?_
      · by_cases hkN : k < N <;> simp only [uLo, hkN, ↓reduceIte] at hk <;> [exact hk; cases hk]
      · split_ifs <;> simp [uLo]
      · split_ifs with hodd <;> simp [binOneThird_apply] <;> omega
    have hv_le : evalBinaryStream vLo ≤ evalBinaryStream binTwoThirds :=
      evalBinaryStream_le_of_imp fun k hk ↦ by
        by_cases hkN : k < N <;> simp only [vLo, hkN, ↓reduceIte] at hk <;> [exact hk; cases hk]
    have hge := (evalBinaryStream_half_bounds (avgBin uLo vLo)).1
      ((hlook uLo vLo hpref).trans hbit)
    rw [heval uLo vLo] at hge
    linarith [evalBinaryStream_binOneThird, evalBinaryStream_binTwoThirds]
  | false =>
    let uHi : Stream' Bool := fun k ↦ if k < N then binOneThird k else true
    let vHi : Stream' Bool := fun k ↦ if k < N then binTwoThirds k else true
    have hpref : ∀ k < N, uHi k = binOneThird k ∧ vHi k = binTwoThirds k :=
      fun k hk ↦ ⟨by simp [uHi, hk], by simp [vHi, hk]⟩
    have hu_lt : evalBinaryStream binOneThird < evalBinaryStream uHi := by
      refine evalBinaryStream_lt_of_imp (fun k hk ↦ ?_) (if N % 2 = 0 then N else N + 1) ?_ ?_
      · by_cases hkN : k < N <;> [simpa [uHi, hkN] using hk; simp [uHi, hkN]]
      · split_ifs with heven <;> simp [binOneThird_apply] <;> omega
      · split_ifs <;> simp [uHi]
    have hv_le : evalBinaryStream binTwoThirds ≤ evalBinaryStream vHi :=
      evalBinaryStream_le_of_imp fun k hk ↦ by
        by_cases hkN : k < N <;> [simpa [vHi, hkN] using hk; simp [vHi, hkN]]
    have hle := (evalBinaryStream_half_bounds (avgBin uHi vHi)).2
      ((hlook uHi vHi hpref).trans hbit)
    rw [heval uHi vHi] at hle
    linarith [evalBinaryStream_binOneThird, evalBinaryStream_binTwoThirds]

/-- Topological formulation of binary carry-propagation discontinuity: no continuous function
`Stream' Bool × Stream' Bool → Stream' Bool` under the Cantor product topology can realize
midpoint averaging. -/
theorem not_exists_continuous_binaryAvg :
    ¬ ∃ avgBin : Stream' Bool → Stream' Bool → Stream' Bool,
      (∀ u v, evalBinaryStream (avgBin u v) =
        (evalBinaryStream u + evalBinaryStream v) / 2) ∧
      (let _ : TopologicalSpace (Stream' Bool) :=
         @Pi.topologicalSpace ℕ (fun _ ↦ Bool) (fun _ ↦ ⊥)
       Continuous (Function.uncurry avgBin)) := by
  rintro ⟨avgBin, heval, hcont⟩
  dsimp only at hcont
  let _ : TopologicalSpace Bool := ⊥
  have _ : DiscreteTopology Bool := discreteTopology_bot Bool
  let _ : TopologicalSpace (Stream' Bool) := @Pi.topologicalSpace ℕ (fun _ ↦ Bool) (fun _ ↦ ⊥)
  refine not_exists_boundedLookahead_binaryAvg ⟨avgBin, heval, ?_⟩
  have hbit0 : Continuous (fun p : Stream' Bool × Stream' Bool ↦ avgBin p.1 p.2 0) :=
    (continuous_apply (0 : ℕ)).comp
      (show Continuous (fun p : Stream' Bool × Stream' Bool ↦ (avgBin p.1 p.2 : ℕ → Bool))
        from hcont)
  have hpre :
      {p : Stream' Bool × Stream' Bool | avgBin p.1 p.2 0 = avgBin binOneThird binTwoThirds 0} ∈
        𝓝 (binOneThird, binTwoThirds) :=
    ((isOpen_discrete _ : IsOpen ({avgBin binOneThird binTwoThirds 0} : Set Bool)).preimage
      hbit0).mem_nhds rfl
  rw [nhds_prod_eq] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨I, hI, hIU⟩ := mem_nhds_stream_iff.mp hU
  obtain ⟨J, hJ, hJV⟩ := mem_nhds_stream_iff.mp hV
  refine ⟨max (hI.toFinset.sup id) (hJ.toFinset.sup id) +
    1, fun u v huv ↦ hUV (Set.mk_mem_prod ?_ ?_)⟩
  · exact hIU u fun k hk ↦ (huv k (Nat.lt_succ_of_le
      (le_trans (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hk)) (le_max_left _ _)))).1
  · exact hJV v fun k hk ↦ (huv k (Nat.lt_succ_of_le
      (le_trans (Finset.le_sup (f := id) (hJ.mem_toFinset.mpr hk)) (le_max_right _ _)))).2

/-! ### Section 4: Negation, Half-Shifts, and Online Lookahead-2 Midpoint Averaging -/

/-- `PaperLib.Real.coINegStream` is an involution on `SignedDigitStream`. -/
theorem signedDigitNeg_involutive : Function.Involutive PaperLib.Real.coINegStream :=
  PaperLib.Real.coINegStream_coINegStream

/-- `PaperLib.Real.coINegStream` is an exact isometry with respect to the Baire ultrametric. -/
theorem signedDigitNeg_dist (u v : SignedDigitStream) :
    signedDigitBaireDist (PaperLib.Real.coINegStream u) (PaperLib.Real.coINegStream v) =
      signedDigitBaireDist u v := by
  classical
  have hinj : ∀ d₁ d₂ : PaperLib.Real.SignedDigit, d₁.neg = d₂.neg ↔ d₁ = d₂ :=
    fun d₁ d₂ ↦ by cases d₁ <;> cases d₂ <;> decide
  by_cases huv : u = v
  · subst huv; simp
  · have hne : PaperLib.Real.coINegStream u ≠ PaperLib.Real.coINegStream v :=
      fun heq ↦ huv (signedDigitNeg_involutive.injective heq)
    rw [signedDigitBaireDist_of_ne huv, signedDigitBaireDist_of_ne hne]
    congr 1
    exact @Nat.find_congr' _ _ (Classical.decPred _) (Classical.decPred _)
      (exists_ne_of_ne_signedDigitStream hne) (exists_ne_of_ne_signedDigitStream huv)
      (fun {k} ↦ by simp only [PaperLib.Real.coINegStream_def]; exact (hinj (u k) (v k)).not)

/-- `PaperLib.Real.coINegStream` is `1`-Lipschitz in the Baire ultrametric. -/
theorem signedDigitNeg_lipschitz :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    LipschitzWith 1 PaperLib.Real.coINegStream := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  rw [signedDigitMetricSpace_dist, signedDigitMetricSpace_dist, signedDigitNeg_dist]; simp

/-- `PaperLib.Real.coINegStream` is continuous in the Cantor product topology. -/
theorem signedDigitNeg_continuous :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous PaperLib.Real.coINegStream := by
  let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
  let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
  have _ : DiscreteTopology PaperLib.Real.SignedDigit :=
    discreteTopology_bot PaperLib.Real.SignedDigit
  exact continuous_pi fun n ↦ Continuous.comp (g := PaperLib.Real.SignedDigit.neg)
    continuous_of_discreteTopology (continuous_signedDigitStream_eval n)

/-- Prepending a signed digit `d` implements the affine half-shift `x ↦ (d + x) / 2`. -/
@[expose] def signedDigitHalfShift (d : PaperLib.Real.SignedDigit) (s : SignedDigitStream) :
    SignedDigitStream := d :: s

/-- Definitional expansion of `signedDigitHalfShift`. -/
theorem signedDigitHalfShift_def (d : PaperLib.Real.SignedDigit) (s : SignedDigitStream) :
    signedDigitHalfShift d s = d :: s := rfl

/-- `signedDigitHalfShift d s` evaluates to `(d.toReal + PaperLib.Real.evalSignedDigit s) / 2`. -/
@[simp]
theorem evalSignedDigit_signedDigitHalfShift (d : PaperLib.Real.SignedDigit) (s : SignedDigitStream)
    :
    PaperLib.Real.evalSignedDigit (signedDigitHalfShift d s) =
      (d.toReal + PaperLib.Real.evalSignedDigit s) / 2 :=
  PaperLib.Real.evalSignedDigit_cons d s

/-- `signedDigitHalfShift d` is a `(1 / 2)`-contraction in the Baire ultrametric. -/
theorem signedDigitHalfShift_lipschitz (d : PaperLib.Real.SignedDigit) :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    LipschitzWith ((2 : NNReal)⁻¹) (signedDigitHalfShift d) := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  rw [signedDigitMetricSpace_dist, signedDigitMetricSpace_dist]
  by_cases huv : u = v
  · subst huv; simp
  · let n := firstDiffIdx u v huv
    have hagree : ∀ k < n + 1, signedDigitHalfShift d u k = signedDigitHalfShift d v k :=
      fun k hk ↦ by cases k with | zero => rfl | succ m => exact firstDiffIdx_min huv (by omega)
    have hpow : ((2 : ℝ)⁻¹) ^ (n + 1) = (((2 : NNReal)⁻¹ : NNReal) : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
      rw [pow_succ']; push_cast; rfl
    rw [signedDigitBaireDist_of_ne huv, ← hpow]
    exact (signedDigitBaireDist_le_pow_iff _ _ (n + 1)).mpr hagree

/-- Online affine half-shift `s ↦ (1 + ρ(s)) / 2` implemented via `PaperLib.Real.coIAvgStream`. -/
@[expose] def signedDigitShiftOneHalf (s : SignedDigitStream) : SignedDigitStream :=
  PaperLib.Real.coIAvgStream PaperLib.Real.coIOneStream s

/-- Definitional expansion of `signedDigitShiftOneHalf`. -/
theorem signedDigitShiftOneHalf_def (s : SignedDigitStream) :
    signedDigitShiftOneHalf s = PaperLib.Real.coIAvgStream PaperLib.Real.coIOneStream s := rfl

/-- `signedDigitShiftOneHalf s` evaluates to `(1 + PaperLib.Real.evalSignedDigit s) / 2`. -/
@[simp]
theorem evalSignedDigit_signedDigitShiftOneHalf (s : SignedDigitStream) :
    PaperLib.Real.evalSignedDigit (signedDigitShiftOneHalf s) =
      (1 + PaperLib.Real.evalSignedDigit s) / 2 := by
  rw [signedDigitShiftOneHalf_def, PaperLib.Real.evalSignedDigit_coIAvgStream,
    PaperLib.Real.evalSignedDigit_coIOneStream]

private theorem coIAvgStep_strCoRec_get_eq_of_prefix :
    ∀ (n : ℕ) (c : ℤ) (s₁ s₂ t₁ t₂ : SignedDigitStream),
      (∀ k ≤ n, s₁ k = t₁ k ∧ s₂ k = t₂ k) →
        (PaperLib.Real.strCoRec (c, s₁, s₂) PaperLib.Real.coIAvgStep).get n =
          (PaperLib.Real.strCoRec (c, t₁, t₂) PaperLib.Real.coIAvgStep).get n
  | 0, c, s₁, s₂, t₁, t₂, h => by
    have hsh : s₁.head = t₁.head := (h 0 (le_refl 0)).1
    have hth : s₂.head = t₂.head := (h 0 (le_refl 0)).2
    change (PaperLib.Real.strCoRec (c, s₁, s₂) PaperLib.Real.coIAvgStep).head =
      (PaperLib.Real.strCoRec (c, t₁, t₂) PaperLib.Real.coIAvgStep).head
    rw [PaperLib.Real.head_strCoRec, PaperLib.Real.head_strCoRec, PaperLib.Real.coIAvgStep_def,
      PaperLib.Real.coIAvgStep_def, hsh, hth]
    dsimp only; split_ifs <;> rfl
  | n + 1, c, s₁, s₂, t₁, t₂, h => by
    have hsh : s₁.head = t₁.head := (h 0 (Nat.zero_le _)).1
    have hth : s₂.head = t₂.head := (h 0 (Nat.zero_le _)).2
    change ((PaperLib.Real.strCoRec (c, s₁, s₂) PaperLib.Real.coIAvgStep).tail).get n =
      ((PaperLib.Real.strCoRec (c, t₁, t₂) PaperLib.Real.coIAvgStep).tail).get n
    rw [PaperLib.Real.tail_strCoRec, PaperLib.Real.tail_strCoRec, PaperLib.Real.coIAvgStep_def,
      PaperLib.Real.coIAvgStep_def]
    dsimp only; rw [← hsh, ← hth]
    split_ifs <;> exact coIAvgStep_strCoRec_get_eq_of_prefix n _ _ _ _ _
      fun k hk ↦ h (k + 1) (Nat.succ_le_succ hk)

/-- General bounded lookahead-2 theorem for `PaperLib.Real.coIAvgStream`: agreement on `< n + 2`
prefix digits of both inputs determines output digits `≤ n`. -/
theorem coIAvgStream_boundedLookahead (u₁ u₂ v₁ v₂ : SignedDigitStream) (n : ℕ)
    (h : ∀ k < n + 2, u₁ k = u₂ k ∧ v₁ k = v₂ k) :
    ∀ i ≤ n, PaperLib.Real.coIAvgStream u₁ v₁ i = PaperLib.Real.coIAvgStream u₂ v₂ i := by
  intro i hi
  have hc : u₁.head.toInt + v₁.head.toInt = u₂.head.toInt + v₂.head.toInt := by
    have hu0 : u₁.head = u₂.head := (h 0 (by omega)).1
    have hv0 : v₁.head = v₂.head := (h 0 (by omega)).2
    rw [hu0, hv0]
  rw [PaperLib.Real.coIAvgStream_def, PaperLib.Real.coIAvgStream_def, hc]
  exact coIAvgStep_strCoRec_get_eq_of_prefix i _ u₁.tail v₁.tail u₂.tail v₂.tail
    fun k hk ↦ h (k + 1) (by omega)

private lemma signedDigitBaireDist_binary_le_of_lookahead
    (f : SignedDigitStream → SignedDigitStream → SignedDigitStream) (L : ℕ)
    (hlook : ∀ (u₁ u₂ v₁ v₂ : SignedDigitStream) (n : ℕ),
      (∀ k < n + (L + 1), u₁ k = u₂ k ∧ v₁ k = v₂ k) → ∀ i ≤ n, f u₁ v₁ i = f u₂ v₂ i)
    (u₁ u₂ v₁ v₂ : SignedDigitStream) :
    signedDigitBaireDist (f u₁ v₁) (f u₂ v₂) ≤
      (2 : ℝ) ^ L * max (signedDigitBaireDist u₁ u₂) (signedDigitBaireDist v₁ v₂) := by
  classical
  by_cases h1 : u₁ = u₂ ∧ v₁ = v₂
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · have hex : ∃ k : ℕ, ¬ (u₁ k = u₂ k ∧ v₁ k = v₂ k) := by
      by_contra hall; push Not at hall
      exact h1 ⟨Stream'.ext fun k ↦ (hall k).1, Stream'.ext fun k ↦ (hall k).2⟩
    let m := Nat.find hex
    have hmax : ((2 : ℝ)⁻¹) ^ m ≤
        max (signedDigitBaireDist u₁ u₂) (signedDigitBaireDist v₁ v₂) := by
      by_contra hlt; push Not at hlt
      exact Nat.find_spec hex
        ⟨(signedDigitBaireDist_lt_pow_iff u₁ u₂ m).mp
            (lt_of_le_of_lt (le_max_left _ _) hlt) m (le_refl m),
         (signedDigitBaireDist_lt_pow_iff v₁ v₂ m).mp
            (lt_of_le_of_lt (le_max_right _ _) hlt) m (le_refl m)⟩
    have hunit : (2 : ℝ) ^ L * ((2 : ℝ)⁻¹) ^ L = 1 := by rw [← mul_pow]; norm_num
    by_cases hm : L + 1 ≤ m
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n + (L + 1) := ⟨m - (L + 1), by omega⟩
      have hdist_out : signedDigitBaireDist (f u₁ v₁) (f u₂ v₂) ≤ ((2 : ℝ)⁻¹) ^ (n + 1) :=
        (signedDigitBaireDist_le_pow_iff _ _ (n + 1)).mpr fun i hi ↦
          hlook u₁ u₂ v₁ v₂ n (fun k hk ↦ by
            by_contra hbad; have := Nat.find_min' hex hbad; omega) i (Nat.lt_succ_iff.mp hi)
      have hpow : ((2 : ℝ)⁻¹) ^ (n + 1) = (2 : ℝ) ^ L * ((2 : ℝ)⁻¹) ^ m := by
        rw [hn, show n + (L + 1) = L + (n + 1) by omega, pow_add _ L (n + 1), ← mul_assoc,
          hunit, one_mul]
      exact hdist_out.trans (hpow ▸ mul_le_mul_of_nonneg_left hmax (by positivity))
    · have hleL : ((2 : ℝ)⁻¹) ^ L ≤ ((2 : ℝ)⁻¹) ^ m := inv_two_pow_le_iff.mpr (by omega)
      calc
        signedDigitBaireDist (f u₁ v₁) (f u₂ v₂) ≤ 1 := signedDigitBaireDist_le_one _ _
        _ = (2 : ℝ) ^ L * ((2 : ℝ)⁻¹) ^ L := hunit.symm
        _ ≤ (2 : ℝ) ^ L * max (signedDigitBaireDist u₁ u₂) (signedDigitBaireDist v₁ v₂) :=
          mul_le_mul_of_nonneg_left (hleL.trans hmax) (by positivity)

private lemma continuous_binary_of_lookahead
    (f : SignedDigitStream → SignedDigitStream → SignedDigitStream) (L : ℕ)
    (hlook : ∀ (u₁ u₂ v₁ v₂ : SignedDigitStream) (n : ℕ),
      (∀ k < n + (L + 1), u₁ k = u₂ k ∧ v₁ k = v₂ k) → ∀ i ≤ n, f u₁ v₁ i = f u₂ v₂ i) :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous (Function.uncurry f) := by
  let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
  let _ : TopologicalSpace PaperLib.Real.SignedDigit := signedDigitDiscreteTopology
  have _ : DiscreteTopology PaperLib.Real.SignedDigit :=
    discreteTopology_bot PaperLib.Real.SignedDigit
  refine continuous_pi fun n ↦ ?_
  change Continuous (fun p : SignedDigitStream × SignedDigitStream ↦ f p.1 p.2 n)
  rw [continuous_iff_continuousAt]; rintro ⟨u, v⟩
  rw [ContinuousAt, show 𝓝 (f u v n) =
    pure (f u v n) from congrFun (nhds_discrete PaperLib.Real.SignedDigit) _,
    Filter.tendsto_pure, nhds_prod_eq, Filter.eventually_iff, Filter.mem_prod_iff]
  have hmem (w : SignedDigitStream) :
      {x : SignedDigitStream | ∀ k ∈ (Finset.range (n + (L + 1)) : Set ℕ), x k = w k} ∈ 𝓝 w :=
    mem_nhds_stream_iff.mpr ⟨Finset.range (n + (L + 1)), Finset.finite_toSet _, fun _ h ↦ h⟩
  refine ⟨_, hmem u, _, hmem v, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv'⟩
  exact hlook u' u v' v n
    (fun k hk ↦ ⟨hu' k (Finset.mem_range.mpr hk), hv' k (Finset.mem_range.mpr hk)⟩) n (le_refl n)

/-- Baire ultrametric `2`-Lipschitz bound for `PaperLib.Real.coIAvgStream`. -/
theorem signedDigitBaireDist_coIAvgStream_le (u₁ u₂ v₁ v₂ : SignedDigitStream) :
    signedDigitBaireDist (PaperLib.Real.coIAvgStream u₁ v₁) (PaperLib.Real.coIAvgStream u₂ v₂) ≤
      2 * max (signedDigitBaireDist u₁ u₂) (signedDigitBaireDist v₁ v₂) := by
  simpa using signedDigitBaireDist_binary_le_of_lookahead PaperLib.Real.coIAvgStream 1
    coIAvgStream_boundedLookahead u₁ u₂ v₁ v₂

/-- `Function.uncurry PaperLib.Real.coIAvgStream` is `2`-Lipschitz on `SignedDigitStream ×
SignedDigitStream` with the Baire product metric. -/
theorem lipschitzWith_coIAvgStream_baire :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    LipschitzWith 2 (Function.uncurry PaperLib.Real.coIAvgStream) := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  rw [lipschitzWith_iff_dist_le_mul]; rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  exact signedDigitBaireDist_coIAvgStream_le u₁ u₂ v₁ v₂

/-- `Function.uncurry PaperLib.Real.coIAvgStream` is continuous with respect to the Cantor product
topology. -/
theorem continuous_coIAvgStream_cantor :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous (Function.uncurry PaperLib.Real.coIAvgStream) :=
  continuous_binary_of_lookahead PaperLib.Real.coIAvgStream 1 coIAvgStream_boundedLookahead

/-- Real modulus of continuity for midpoint averaging: `|ρ(avg(u₁,v₁)) - ρ(avg(u₂,v₂))| ≤
(|ρ(u₁) - ρ(u₂)| + |ρ(v₁) - ρ(v₂)|) / 2`. -/
theorem abs_evalSignedDigit_coIAvgStream_sub_le (u₁ u₂ v₁ v₂ : SignedDigitStream) :
    |PaperLib.Real.evalSignedDigit (PaperLib.Real.coIAvgStream u₁ v₁) -
        PaperLib.Real.evalSignedDigit (PaperLib.Real.coIAvgStream u₂ v₂)| ≤
      (|PaperLib.Real.evalSignedDigit u₁ - PaperLib.Real.evalSignedDigit u₂| +
        |PaperLib.Real.evalSignedDigit v₁ - PaperLib.Real.evalSignedDigit v₂|) / 2 := by
  rw [PaperLib.Real.evalSignedDigit_coIAvgStream, PaperLib.Real.evalSignedDigit_coIAvgStream,
    show (PaperLib.Real.evalSignedDigit u₁ + PaperLib.Real.evalSignedDigit v₁) / 2 -
        (PaperLib.Real.evalSignedDigit u₂ + PaperLib.Real.evalSignedDigit v₂) / 2 =
      ((PaperLib.Real.evalSignedDigit u₁ - PaperLib.Real.evalSignedDigit u₂) +
        (PaperLib.Real.evalSignedDigit v₁ - PaperLib.Real.evalSignedDigit v₂)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- Signed-digit stream `0.010101...` representing `1 / 3`. -/
@[expose] def sdOneThird : SignedDigitStream := fun n ↦ if n % 2 = 1 then .one else .zero

/-- Definitional expansion of `sdOneThird`. -/
theorem sdOneThird_def : sdOneThird = fun n ↦ if n % 2 = 1 then .one else .zero := rfl

/-- Coordinate unfolding of `sdOneThird`. -/
@[simp]
theorem sdOneThird_apply (n : ℕ) : sdOneThird n = if n % 2 = 1 then .one else .zero := rfl

/-- Signed-digit stream `0.101010...` representing `2 / 3`. -/
@[expose] def sdTwoThirds : SignedDigitStream := fun n ↦ if n % 2 = 0 then .one else .zero

/-- Definitional expansion of `sdTwoThirds`. -/
theorem sdTwoThirds_def : sdTwoThirds = fun n ↦ if n % 2 = 0 then .one else .zero := rfl

/-- Coordinate unfolding of `sdTwoThirds`. -/
@[simp]
theorem sdTwoThirds_apply (n : ℕ) : sdTwoThirds n = if n % 2 = 0 then .one else .zero := rfl

private theorem sdOneThird_unfold : sdOneThird = .zero :: .one :: sdOneThird := by
  ext n; rcases n with _ | _ | k <;>
    first | rfl | (change sdOneThird (k + 2) = sdOneThird k; simp [sdOneThird_apply])

private theorem sdTwoThirds_unfold : sdTwoThirds = .one :: .zero :: sdTwoThirds := by
  ext n; rcases n with _ | _ | k <;>
    first | rfl | (change sdTwoThirds (k + 2) = sdTwoThirds k; simp [sdTwoThirds_apply])

/-- `sdOneThird` evaluates to `1 / 3`. -/
@[simp]
theorem evalSignedDigit_sdOneThird : PaperLib.Real.evalSignedDigit sdOneThird = 1 / 3 := by
  have h := congrArg PaperLib.Real.evalSignedDigit sdOneThird_unfold
  simp only [PaperLib.Real.evalSignedDigit_cons, PaperLib.Real.SignedDigit.toReal_zero,
    PaperLib.Real.SignedDigit.toReal_one] at h; linarith

/-- `sdTwoThirds` evaluates to `2 / 3`. -/
@[simp]
theorem evalSignedDigit_sdTwoThirds : PaperLib.Real.evalSignedDigit sdTwoThirds = 2 / 3 := by
  have h := congrArg PaperLib.Real.evalSignedDigit sdTwoThirds_unfold
  simp only [PaperLib.Real.evalSignedDigit_cons, PaperLib.Real.SignedDigit.toReal_zero,
    PaperLib.Real.SignedDigit.toReal_one] at h; linarith

/-- Combined midpoint-averaging theorem with bounded lookahead 2, exact real evaluation,
concrete `(1/3, 2/3) ↦ 1/2` evaluation witness, and sharpness witness showing lookahead 1 fails. -/
theorem signedDigit_midpointAverage_boundedLookahead_witness :
    (∀ (u₁ u₂ v₁ v₂ : SignedDigitStream) (n : ℕ),
      (∀ k < n + 2, u₁ k = u₂ k ∧ v₁ k = v₂ k) →
      ∀ i ≤ n, PaperLib.Real.coIAvgStream u₁ v₁ i = PaperLib.Real.coIAvgStream u₂ v₂ i) ∧
    (∀ u v : SignedDigitStream,
      PaperLib.Real.evalSignedDigit (PaperLib.Real.coIAvgStream u v) =
        (PaperLib.Real.evalSignedDigit u + PaperLib.Real.evalSignedDigit v) / 2) ∧
    (PaperLib.Real.evalSignedDigit (PaperLib.Real.coIAvgStream sdOneThird sdTwoThirds) = 1 / 2) ∧
    (∃ u₁ u₂ v : SignedDigitStream,
      u₁ 0 = u₂ 0 ∧ PaperLib.Real.coIAvgStream u₁ v 0 ≠ PaperLib.Real.coIAvgStream u₂ v 0) := by
  refine ⟨coIAvgStream_boundedLookahead, PaperLib.Real.evalSignedDigit_coIAvgStream,
    by rw [PaperLib.Real.evalSignedDigit_coIAvgStream, evalSignedDigit_sdOneThird,
      evalSignedDigit_sdTwoThirds]; norm_num,
    ⟨.zero :: PaperLib.Real.coIOneStream, .zero :: .negOne :: PaperLib.Real.coIZeroStream,
      PaperLib.Real.coIOneStream, rfl, ?_⟩⟩
  change (PaperLib.Real.strCoRec (0 +
    1, PaperLib.Real.coIOneStream, PaperLib.Real.coIOneStream.tail)
      PaperLib.Real.coIAvgStep).head ≠
    (PaperLib.Real.strCoRec (0 +
      1, .negOne :: PaperLib.Real.coIZeroStream, PaperLib.Real.coIOneStream.tail)
      PaperLib.Real.coIAvgStep).head
  rw [PaperLib.Real.head_strCoRec, PaperLib.Real.head_strCoRec, PaperLib.Real.coIAvgStep_def,
    PaperLib.Real.coIAvgStep_def]
  simp [PaperLib.Real.tail_coIOneStream, PaperLib.Real.head_coIOneStream]

/-! ### Section 5: Online Lookahead-3 Multiplication, Affine Half-Shifts, and Lipschitz Bounds -/

private theorem abs_partialSumSignedDigit_le_one_sub (s : SignedDigitStream) (n : ℕ) :
    |PaperLib.Real.partialSumSignedDigit s n| ≤ 1 - ((2 : ℝ)⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PaperLib.Real.partialSumSignedDigit_succ]
    have hpow : (2 : ℝ) ^ (-((n : ℤ) + 1)) = ((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ (n + 1) := by
      rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_neg,
        zpow_one, ← inv_pow, pow_succ', show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; ring
    have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ (n + 1) := by rw [← hpow]; positivity
    have hterm : |PaperLib.Real.evalSignedDigitTerm s n| ≤
      ((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ (n + 1) := by
      rw [PaperLib.Real.evalSignedDigitTerm_def, abs_mul,
        abs_of_nonneg (zpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _), hpow]
      exact mul_le_of_le_one_left hnn (PaperLib.Real.SignedDigit.abs_toReal_le_one _)
    exact (abs_add_le _ _).trans ((add_le_add ih hterm).trans_eq (by ring))

private theorem abs_partialSumSignedDigit_le_one (s : SignedDigitStream) (n : ℕ) :
    |PaperLib.Real.partialSumSignedDigit s n| ≤ 1 :=
  (abs_partialSumSignedDigit_le_one_sub s n).trans (sub_le_self 1 (by positivity))

/-- Corecursive step coalgebra for online signed-digit stream multiplication `coIMulStream` using
`(n, P)` accumulator state, `(n + 3)`-digit rational partial-sum lookahead, and `1 / 4` decision
thresholds. -/
@[expose] def coIMulStep (u v : SignedDigitStream) (st : ℕ × ℚ) :
    PaperLib.Real.SignedDigit × (SignedDigitStream ⊕ (ℕ × ℚ)) :=
  let (n, P) := st
  let A : ℚ := PaperLib.Real.ratPartialSumSignedDigit u (n +
    3) * PaperLib.Real.ratPartialSumSignedDigit v (n + 3)
  let R : ℚ := (2 : ℚ) ^ n * (A - P)
  if R ≤ -1 / 4 then (.negOne, .inr (n + 1, P - (2 : ℚ) ^ (-((n : ℤ) + 1))))
  else if 1 / 4 ≤ R then (.one, .inr (n + 1, P + (2 : ℚ) ^ (-((n : ℤ) + 1))))
  else (.zero, .inr (n + 1, P))

/-- Definitional expansion of `coIMulStep`. -/
theorem coIMulStep_def (u v : SignedDigitStream) (n : ℕ) (P : ℚ) :
    coIMulStep u v (n, P) =
      let A : ℚ :=
        PaperLib.Real.ratPartialSumSignedDigit u (n +
          3) * PaperLib.Real.ratPartialSumSignedDigit v (n + 3)
      let R : ℚ := (2 : ℚ) ^ n * (A - P)
      if R ≤ -1 / 4 then (.negOne, .inr (n + 1, P - (2 : ℚ) ^ (-((n : ℤ) + 1))))
      else if 1 / 4 ≤ R then (.one, .inr (n + 1, P + (2 : ℚ) ^ (-((n : ℤ) + 1))))
      else (.zero, .inr (n + 1, P)) := rfl

/-- Online signed-digit stream multiplication via `PaperLib.Real.strCoRec`. -/
@[expose] def coIMulStream (u v : SignedDigitStream) : SignedDigitStream :=
  PaperLib.Real.strCoRec (0, 0) (coIMulStep u v)

/-- Definitional expansion of `coIMulStream`. -/
theorem coIMulStream_def (u v : SignedDigitStream) :
    coIMulStream u v = PaperLib.Real.strCoRec (0, 0) (coIMulStep u v) := rfl

/-- Correctness of `coIMulStream`: `PaperLib.Real.evalSignedDigit (coIMulStream u v) =
PaperLib.Real.evalSignedDigit u * PaperLib.Real.evalSignedDigit v`. -/
@[simp]
theorem evalSignedDigit_coIMulStream (u v : SignedDigitStream) :
    PaperLib.Real.evalSignedDigit (coIMulStream u v) =
      PaperLib.Real.evalSignedDigit u * PaperLib.Real.evalSignedDigit v := by
  let x := PaperLib.Real.evalSignedDigit u
  let y := PaperLib.Real.evalSignedDigit v
  let Inv : (ℕ × ℚ) → ℝ → Prop := fun (n, P) r ↦ |r| ≤ 1 ∧ r = (2 : ℝ) ^ n * (x * y - (P : ℝ))
  have hx1 : |x| ≤ 1 := PaperLib.Real.abs_evalSignedDigit_le_one u
  have hy1 : |y| ≤ 1 := PaperLib.Real.abs_evalSignedDigit_le_one v
  have hxy1 : |x * y| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hx1 hy1 (abs_nonneg y) zero_le_one).trans_eq (mul_one 1)
  rw [coIMulStream_def]
  refine PaperLib.Real.evalSignedDigit_strCoRec_of_abs_le_one Inv (fun _ _ h ↦ h.1) ?_
    (a := (0, 0)) (x := x * y) ⟨hxy1, by simp⟩
  rintro ⟨n, P⟩ r ⟨hr, hr_eq⟩
  set p := PaperLib.Real.partialSumSignedDigit u (n + 3)
  set q := PaperLib.Real.partialSumSignedDigit v (n + 3)
  have hxp := PaperLib.Real.abs_evalSignedDigit_sub_partialSum_le u (n + 3)
  have hyq := PaperLib.Real.abs_evalSignedDigit_sub_partialSum_le v (n + 3)
  have hpow_step : (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    rw [← show (-((n + 2 : ℕ) : ℤ)) + (-1 : ℤ) = -((n + 3 : ℕ) : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  have hxy_pq : |x * y - p * q| ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    calc
      |x * y - p * q| = |(x - p) * y + p * (y - q)| := by ring_nf
      _ ≤ |x - p| * |y| + |p| * |y - q| := by
        simpa [abs_mul] using abs_add_le ((x - p) * y) (p * (y - q))
      _ ≤ (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) * 1 + 1 * (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) :=
        add_le_add (mul_le_mul hxp hy1 (abs_nonneg y) (zpow_nonneg (by norm_num) _))
          (mul_le_mul (abs_partialSumSignedDigit_le_one u (n + 3)) hyq (abs_nonneg _) zero_le_one)
      _ = (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by rw [mul_one, one_mul, hpow_step]
  let A : ℚ := PaperLib.Real.ratPartialSumSignedDigit u (n +
    3) * PaperLib.Real.ratPartialSumSignedDigit v (n + 3)
  let R : ℚ := (2 : ℚ) ^ n * (A - P)
  have hR_cast : (R : ℝ) = (2 : ℝ) ^ n * (p * q - (P : ℝ)) := by
    have hA : (A : ℝ) = p * q := by dsimp only [A, p, q]; push_cast; rfl
    simp only [R, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, hA]
  have hrR : |r - (R : ℝ)| ≤ 1 / 4 := by
    have hpow2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) = 1 / 4 := by
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (n : ℤ) + -((n + 2 : ℕ) : ℤ) = -2 by omega]; norm_num
    rw [show r - (R : ℝ) = (2 : ℝ) ^ n * (x * y - p * q) by rw [hr_eq, hR_cast]; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hxy_pq (by positivity)).trans_eq hpow2
  obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hr
  obtain ⟨hdiff_lo, hdiff_hi⟩ := abs_le.mp hrR
  have hstep_pow : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-((n : ℤ) + 1)) = 1 := by
    rw [← zpow_natCast (2 : ℝ) (n + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show ((n + 1 : ℕ) : ℤ) + -((n : ℤ) + 1) = 0 by omega, zpow_zero]
  rw [coIMulStep_def]; dsimp only
  split_ifs with hR1 hR2
  · have hR1r : (R : ℝ) ≤ -1 / 4 := by
      dsimp only [R, A]; simpa using (Rat.cast_le (K := ℝ)).mpr hR1
    refine ⟨2 * r + 1, ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · push_cast; rw [hr_eq, ← hstep_pow, pow_succ']; ring
    · simp only [PaperLib.Real.SignedDigit.toReal_negOne]; ring
  · have hR2r : (1 / 4 : ℝ) ≤ (R : ℝ) := by
      dsimp only [R, A]; simpa using (Rat.cast_le (K := ℝ)).mpr hR2
    refine ⟨2 * r - 1, ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · push_cast; rw [hr_eq, ← hstep_pow, pow_succ']; ring
    · simp only [PaperLib.Real.SignedDigit.toReal_one]; ring
  · have hR1r : (-1 / 4 : ℝ) < (R : ℝ) := by
      dsimp only [R, A]; simpa using (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hR1)
    have hR2r : (R : ℝ) < 1 / 4 := by
      dsimp only [R, A]; simpa using (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hR2)
    refine ⟨2 * r, ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [hr_eq, pow_succ']; ring
    · simp only [PaperLib.Real.SignedDigit.toReal_zero, zero_add]; ring

private theorem ratPartialSumSignedDigit_congr {s₁ s₂ : SignedDigitStream} {m : ℕ}
    (h : ∀ k < m, s₁ k = s₂ k) :
    PaperLib.Real.ratPartialSumSignedDigit s₁ m = PaperLib.Real.ratPartialSumSignedDigit s₂ m := by
  simp only [PaperLib.Real.ratPartialSumSignedDigit_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Stream'.get, h k (Finset.mem_range.mp hk)]; rfl

private theorem coIMulStep_strCoRec_get_eq_of_prefix :
    ∀ (j n : ℕ) (P : ℚ) (u₁ u₂ v₁ v₂ : SignedDigitStream),
      (∀ k < n + j + 3, u₁ k = u₂ k ∧ v₁ k = v₂ k) →
        (PaperLib.Real.strCoRec (n, P) (coIMulStep u₁ v₁)).get j =
          (PaperLib.Real.strCoRec (n, P) (coIMulStep u₂ v₂)).get j
  | 0, n, P, u₁, u₂, v₁, v₂, h => by
    have hu := ratPartialSumSignedDigit_congr (m := n + 3) fun k hk ↦ (h k (by omega)).1
    have hv := ratPartialSumSignedDigit_congr (m := n + 3) fun k hk ↦ (h k (by omega)).2
    change (PaperLib.Real.strCoRec (n, P) (coIMulStep u₁ v₁)).head =
      (PaperLib.Real.strCoRec (n, P) (coIMulStep u₂ v₂)).head
    rw [PaperLib.Real.head_strCoRec, PaperLib.Real.head_strCoRec, coIMulStep_def, coIMulStep_def,
      hu, hv]
  | j + 1, n, P, u₁, u₂, v₁, v₂, h => by
    have hu := ratPartialSumSignedDigit_congr (m := n + 3) fun k hk ↦ (h k (by omega)).1
    have hv := ratPartialSumSignedDigit_congr (m := n + 3) fun k hk ↦ (h k (by omega)).2
    change ((PaperLib.Real.strCoRec (n, P) (coIMulStep u₁ v₁)).tail).get j =
      ((PaperLib.Real.strCoRec (n, P) (coIMulStep u₂ v₂)).tail).get j
    rw [PaperLib.Real.tail_strCoRec, PaperLib.Real.tail_strCoRec, coIMulStep_def, coIMulStep_def,
      hu, hv]
    dsimp only
    split_ifs <;> exact coIMulStep_strCoRec_get_eq_of_prefix j (n + 1) _ _ _ _ _
      fun k hk ↦ h k (by omega)

/-- Bounded lookahead-3 theorem for `coIMulStream`: digit `i ≤ n` depends only on the first
`n + 3` digits of `u` and `v`. -/
theorem coIMulStream_boundedLookahead (u₁ u₂ v₁ v₂ : SignedDigitStream) (n : ℕ)
    (h : ∀ k < n + 3, u₁ k = u₂ k ∧ v₁ k = v₂ k) :
    ∀ i ≤ n, coIMulStream u₁ v₁ i = coIMulStream u₂ v₂ i := fun i _ ↦ by
  rw [coIMulStream_def, coIMulStream_def]
  exact coIMulStep_strCoRec_get_eq_of_prefix i 0 0 u₁ u₂ v₁ v₂ fun k hk ↦ h k (by omega)

/-- Baire ultrametric `4`-Lipschitz bound for `coIMulStream`. -/
theorem signedDigitBaireDist_coIMulStream_le (u₁ u₂ v₁ v₂ : SignedDigitStream) :
    signedDigitBaireDist (coIMulStream u₁ v₁) (coIMulStream u₂ v₂) ≤
      4 * max (signedDigitBaireDist u₁ u₂) (signedDigitBaireDist v₁ v₂) := by
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    signedDigitBaireDist_binary_le_of_lookahead coIMulStream 2
      coIMulStream_boundedLookahead u₁ u₂ v₁ v₂

/-- `Function.uncurry coIMulStream` is `4`-Lipschitz in the Baire product metric. -/
theorem lipschitzWith_coIMulStream_baire :
    let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
    LipschitzWith 4 (Function.uncurry coIMulStream) := by
  let _ : MetricSpace SignedDigitStream := signedDigitMetricSpace
  rw [lipschitzWith_iff_dist_le_mul]; rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  exact signedDigitBaireDist_coIMulStream_le u₁ u₂ v₁ v₂

/-- `Function.uncurry coIMulStream` is continuous in the Cantor product topology. -/
theorem continuous_coIMulStream_cantor :
    let _ : TopologicalSpace SignedDigitStream := signedDigitTopology
    Continuous (Function.uncurry coIMulStream) :=
  continuous_binary_of_lookahead coIMulStream 2 coIMulStream_boundedLookahead

/-- Lipschitz bound on `ℝ` for `coIMulStream`:
`|ρ(coIMulStream u₁ v₁) - ρ(coIMulStream u₂ v₂)| ≤ |ρ(u₁) - ρ(u₂)| + |ρ(v₁) - ρ(v₂)|`. -/
theorem signedDigit_mul_lipschitz (u₁ u₂ v₁ v₂ : SignedDigitStream) :
    |PaperLib.Real.evalSignedDigit (coIMulStream u₁ v₁) -
      PaperLib.Real.evalSignedDigit (coIMulStream u₂ v₂)| ≤
      |PaperLib.Real.evalSignedDigit u₁ - PaperLib.Real.evalSignedDigit u₂| +
        |PaperLib.Real.evalSignedDigit v₁ - PaperLib.Real.evalSignedDigit v₂| := by
  rw [evalSignedDigit_coIMulStream, evalSignedDigit_coIMulStream]
  calc
    |PaperLib.Real.evalSignedDigit u₁ * PaperLib.Real.evalSignedDigit v₁ -
        PaperLib.Real.evalSignedDigit u₂ * PaperLib.Real.evalSignedDigit v₂| =
      |(PaperLib.Real.evalSignedDigit u₁ -
        PaperLib.Real.evalSignedDigit u₂) * PaperLib.Real.evalSignedDigit v₁ +
        PaperLib.Real.evalSignedDigit u₂ * (PaperLib.Real.evalSignedDigit v₁ -
          PaperLib.Real.evalSignedDigit v₂)| := by
      ring_nf
    _ ≤ |PaperLib.Real.evalSignedDigit u₁ -
      PaperLib.Real.evalSignedDigit u₂| * |PaperLib.Real.evalSignedDigit v₁| +
        |PaperLib.Real.evalSignedDigit u₂| * |PaperLib.Real.evalSignedDigit v₁ -
          PaperLib.Real.evalSignedDigit v₂| := by
      simpa [abs_mul] using abs_add_le
        ((PaperLib.Real.evalSignedDigit u₁ -
          PaperLib.Real.evalSignedDigit u₂) * PaperLib.Real.evalSignedDigit v₁)
        (PaperLib.Real.evalSignedDigit u₂ * (PaperLib.Real.evalSignedDigit v₁ -
          PaperLib.Real.evalSignedDigit v₂))
    _ ≤ |PaperLib.Real.evalSignedDigit u₁ - PaperLib.Real.evalSignedDigit u₂| * 1 +
        1 * |PaperLib.Real.evalSignedDigit v₁ - PaperLib.Real.evalSignedDigit v₂| :=
      add_le_add (mul_le_mul_of_nonneg_left (PaperLib.Real.abs_evalSignedDigit_le_one v₁)
        (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (PaperLib.Real.abs_evalSignedDigit_le_one u₂) (abs_nonneg _))
    _ = |PaperLib.Real.evalSignedDigit u₁ - PaperLib.Real.evalSignedDigit u₂| +
        |PaperLib.Real.evalSignedDigit v₁ - PaperLib.Real.evalSignedDigit v₂| := by ring

/-- Multiplication on `Set.Icc (-1 : ℝ) 1` is `1`-Lipschitz in the left factor. -/
theorem lipschitzWith_signedDigit_mul_left (y : Set.Icc (-1 : ℝ) 1) :
    LipschitzWith 1 (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) * (y : ℝ)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
  change |(x₁ : ℝ) * (y : ℝ) - (x₂ : ℝ) * (y : ℝ)| ≤ (1 : ℝ) * |(x₁ : ℝ) - (x₂ : ℝ)|
  rw [← sub_mul, abs_mul, one_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr y.2)

/-- Multiplication on `Set.Icc (-1 : ℝ) 1` is `1`-Lipschitz in the right factor. -/
theorem lipschitzWith_signedDigit_mul_right (x : Set.Icc (-1 : ℝ) 1) :
    LipschitzWith 1 (fun y : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) * (y : ℝ)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
  change |(x : ℝ) * (y₁ : ℝ) - (x : ℝ) * (y₂ : ℝ)| ≤ (1 : ℝ) * |(y₁ : ℝ) - (y₂ : ℝ)|
  rw [← mul_sub, abs_mul, one_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr x.2)

/-- Online affine half-shift `(a, x, b) ↦ (ρ(a) * ρ(x) + ρ(b)) / 2` over `SignedDigitStream`. -/
@[expose] def signedDigitAffineHalfShift (a x b : SignedDigitStream) : SignedDigitStream :=
  PaperLib.Real.coIAvgStream (coIMulStream a x) b

/-- Definitional expansion of `signedDigitAffineHalfShift`. -/
theorem signedDigitAffineHalfShift_def (a x b : SignedDigitStream) :
    signedDigitAffineHalfShift a x b = PaperLib.Real.coIAvgStream (coIMulStream a x) b := rfl

/-- `signedDigitAffineHalfShift a x b` evaluates to `(ρ(a) * ρ(x) + ρ(b)) / 2`. -/
@[simp]
theorem evalSignedDigit_signedDigitAffineHalfShift (a x b : SignedDigitStream) :
    PaperLib.Real.evalSignedDigit (signedDigitAffineHalfShift a x b) =
      (PaperLib.Real.evalSignedDigit a * PaperLib.Real.evalSignedDigit x +
        PaperLib.Real.evalSignedDigit b) / 2 := by
  rw [signedDigitAffineHalfShift_def, PaperLib.Real.evalSignedDigit_coIAvgStream,
    evalSignedDigit_coIMulStream]

/-- Bounded lookahead for `signedDigitAffineHalfShift`: output digits `≤ n` depend only on
`< n + 4` prefix digits of `a, x` and `< n + 2` prefix digits of `b`. -/
theorem signedDigitAffineHalfShift_boundedLookahead
    (a₁ a₂ x₁ x₂ b₁ b₂ : SignedDigitStream) (n : ℕ)
    (ha : ∀ k < n + 4, a₁ k = a₂ k) (hx : ∀ k < n + 4, x₁ k = x₂ k)
    (hb : ∀ k < n + 2, b₁ k = b₂ k) :
    ∀ i ≤ n, signedDigitAffineHalfShift a₁ x₁ b₁ i = signedDigitAffineHalfShift a₂ x₂ b₂ i :=
  fun i hi ↦ coIAvgStream_boundedLookahead (coIMulStream a₁ x₁) (coIMulStream a₂ x₂) b₁ b₂ n
    (fun k hk ↦ ⟨coIMulStream_boundedLookahead a₁ a₂ x₁ x₂ (n + 1)
      (fun j hj ↦ ⟨ha j (by omega), hx j (by omega)⟩) k (Nat.lt_succ_iff.mp hk), hb k hk⟩) i hi

/-- Non-vacuity witness for `coIMulStream`: `(1 / 2) * (-1 / 2) = -1 / 4`. -/
theorem evalSignedDigit_coIMulStream_half_negHalf :
    PaperLib.Real.evalSignedDigit
      (coIMulStream (.one :: PaperLib.Real.coIZeroStream)
        (PaperLib.Real.coINegStream (.one :: PaperLib.Real.coIZeroStream))) = -1 / 4 := by
  rw [evalSignedDigit_coIMulStream, PaperLib.Real.evalSignedDigit_coINegStream]; simp; norm_num

/-- Sharpness witness for `coIMulStream_boundedLookahead`: inspecting only `< 2` prefix digits is
insufficient to determine digit `0` of `coIMulStream u v`. -/
theorem exists_coIMulStream_lookahead_two_ne :
    ∃ u₁ u₂ v : SignedDigitStream,
      (∀ k < 2, u₁ k = u₂ k) ∧ coIMulStream u₁ v 0 ≠ coIMulStream u₂ v 0 := by
  let u₁ : SignedDigitStream := .zero :: .one :: .zero :: PaperLib.Real.coIZeroStream
  let u₂ : SignedDigitStream := .zero :: .one :: .one :: PaperLib.Real.coIZeroStream
  let v : SignedDigitStream := PaperLib.Real.coIOneStream
  refine ⟨u₁, u₂, v, fun k hk ↦ by rcases k with _ | _ | k <;> [rfl; rfl; omega], ?_⟩
  have hu₁ : PaperLib.Real.ratPartialSumSignedDigit u₁ 3 = 1 / 4 := by
    simp [u₁, PaperLib.Real.ratPartialSumSignedDigit_succ,
      PaperLib.Real.ratPartialSumSignedDigit_zero]; norm_num
  have hu₂ : PaperLib.Real.ratPartialSumSignedDigit u₂ 3 = 3 / 8 := by
    simp [u₂, PaperLib.Real.ratPartialSumSignedDigit_succ,
      PaperLib.Real.ratPartialSumSignedDigit_zero]; norm_num
  have hv : PaperLib.Real.ratPartialSumSignedDigit v 3 = 7 / 8 := by
    simp [v, PaperLib.Real.ratPartialSumSignedDigit_succ,
      PaperLib.Real.ratPartialSumSignedDigit_zero,
      PaperLib.Real.coIOneStream_def]; norm_num
  change (PaperLib.Real.strCoRec (0, 0) (coIMulStep u₁ v)).head ≠
    (PaperLib.Real.strCoRec (0, 0) (coIMulStep u₂ v)).head
  rw [PaperLib.Real.head_strCoRec, PaperLib.Real.head_strCoRec, coIMulStep_def, coIMulStep_def]
  dsimp only; rw [hu₁, hu₂, hv]; norm_num

end Data.StreamSeqSignedReal
