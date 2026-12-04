module

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Aldous--Rebolledo Tightness Criterion Interface

This module defines the reusable interface for the Aldous--Rebolledo tightness criterion for
sequences of real-valued c\`adl\`ag stochastic processes indexed by `ℝ≥0`:

* `ProbabilityTheory.IsSequenceTight`: tightness of the sequence of laws `(P n).map (X n)` in a
  topological measurable space `E`.
* `ProbabilityTheory.SatisfiesAldousStoppingCondition`: the Aldous stopping-time equicontinuity
  condition on a horizon `[0, T]` with respect to a sequence of filtrations.
* `ProbabilityTheory.SatisfiesAldousRebolledoCriterion`: the combined hypothesis consisting of
  c\`adl\`ag sample paths, pointwise marginal tightness on `[0, T]`, and the Aldous stopping
  condition on `[0, T]`.

We establish unfolding APIs (`_def` and `@[simp]` `_iff`), closure under subsequences, continuous
pushforwards, negation, time-independent shifts, scalar multiplication, and horizon restriction
(proved via Tonelli's theorem for jointly measurable processes), together with positive and
negative witnesses demonstrating non-vacuity and sharpness.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section SequentialTightness

/-- A sequence of random elements `X n : Ω n → E` on measure spaces `(Ω n, P n)` is tight if the
range of their pushforward measures `{(P n).map (X n) | n ∈ ℕ}` is a tight set of measures. -/
def IsSequenceTight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) : Prop :=
  IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n))

/-- Unfolding equivalence for `IsSequenceTight`. -/
@[simp]
theorem isSequenceTight_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) :
    IsSequenceTight P X ↔ IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) :=
  Iff.rfl

/-- Definitional equality for `IsSequenceTight`. -/
theorem isSequenceTight_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) :
    IsSequenceTight P X = IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) :=
  propext (isSequenceTight_iff P X)

/-- Explicit compact-set characterization of `IsSequenceTight`. -/
theorem isSequenceTight_iff_exists_isCompact {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) :
    IsSequenceTight P X ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, (P n).map (X n) Kᶜ ≤ ε := by
  rw [isSequenceTight_iff, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Tightness is inherited by any sequence whose set of laws is contained in that of a tight
sequence. -/
theorem isSequenceTight_of_range_subset {Ω Ω' : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E}
    {Q : ∀ n, Measure (Ω' n)} {Y : ∀ n, Ω' n → E}
    (h : IsSequenceTight P X)
    (hsub : (Set.range fun n ↦ (Q n).map (Y n)) ⊆ Set.range fun n ↦ (P n).map (X n)) :
    IsSequenceTight Q Y :=
  h.subset hsub

/-- Any constant deterministic sequence of random elements in a space with measurable singletons
is tight. -/
theorem isSequenceTight_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : ∀ n, Measure (Ω n)) (c : E) :
    IsSequenceTight P (fun _ _ ↦ c) := by
  rw [isSequenceTight_iff_exists_isCompact]
  intro ε _
  refine ⟨{c}, isCompact_singleton, fun n ↦ ?_⟩
  rw [Measure.map_const, smul_apply, smul_eq_mul, Measure.dirac_apply c {c}ᶜ,
    Set.indicator_of_notMem (by simp), mul_zero]
  exact zero_le

/-- A constant sequence of random elements with the same finite pushforward measure on a complete
second-countable pseudometric Borel space is tight. -/
theorem isSequenceTight_const_measure {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [IsCompletelyPseudoMetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → E) :
    IsSequenceTight (fun _ : ℕ ↦ P) (fun _ ↦ X) := by
  rw [isSequenceTight_iff]
  have hsub : (Set.range fun _ : ℕ ↦ P.map X) ⊆ {P.map X} := by
    rintro _ ⟨_, rfl⟩
    exact Set.mem_singleton _
  exact (isTightMeasureSet_singleton (μ := P.map X)).subset hsub

/-- A sequence of random elements taking values in a fixed compact measurable set is tight. -/
theorem isSequenceTight_of_mem_compact {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E} {K : Set E}
    (hK : IsCompact K) (hKm : MeasurableSet K) (hX : ∀ n, AEMeasurable (X n) (P n))
    (hmem : ∀ n ω, X n ω ∈ K) :
    IsSequenceTight P X := by
  rw [isSequenceTight_iff_exists_isCompact]
  intro ε _
  refine ⟨K, hK, fun n ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hX n) hKm.compl]
  have hempty : X n ⁻¹' Kᶜ = ∅ := by
    ext ω
    simp [hmem n ω]
  rw [hempty, measure_empty]
  exact zero_le

/-- Passing to any subsequence preserves sequential tightness. -/
theorem IsSequenceTight.subseq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E}
    (h : IsSequenceTight P X) (φ : ℕ → ℕ) :
    IsSequenceTight (fun k ↦ P (φ k)) (fun k ↦ X (φ k)) :=
  isSequenceTight_of_range_subset h (by rintro _ ⟨k, rfl⟩; exact ⟨φ k, rfl⟩)

/-- Post-composition with a continuous map into a Hausdorff Borel space preserves sequential
tightness whenever the random elements are almost everywhere measurable. -/
theorem IsSequenceTight.comp_continuous {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E}
    (h : IsSequenceTight P X) (hX : ∀ n, AEMeasurable (X n) (P n))
    {g : E → F} (hg : Continuous g) :
    IsSequenceTight P (fun n ↦ g ∘ X n) := by
  rw [isSequenceTight_iff] at h ⊢
  have hmap : IsTightMeasureSet (Measure.map g '' Set.range fun n ↦ (P n).map (X n)) :=
    h.map hg
  refine hmap.subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨(P n).map (X n), ⟨n, rfl⟩, ?_⟩
  exact hg.measurable.aemeasurable.map_map_of_aemeasurable (hX n)

end SequentialTightness

section AldousStoppingCondition

/-- A sequence of real-valued processes `Y n : ℝ≥0 → Ω n → ℝ` satisfies the Aldous stopping
condition on `[0, T]` with respect to filtrations `ℱ n` if for every sequence of `ℱ n`-stopping
times `τ n ≤ T` and every `ε > 0`, there exist `δ > 0` and `n₀ : ℕ` such that all increments
over deterministic shifts `θ ≤ δ` truncated at `T` exceed `ε` with probability at most `ε` for
every `n ≥ n₀`. -/
def SatisfiesAldousStoppingCondition {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) : Prop :=
  ∀ (τ : ∀ n, Ω n → ℝ≥0),
    (∀ n, IsStoppingTime (ℱ n) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) →
    (∀ n ω, τ n ω ≤ T) →
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ≥0, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ : ℝ≥0, θ ≤ δ →
        P n {ω | ε < |Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω|} ≤ ENNReal.ofReal ε

/-- Unfolding equivalence for `SatisfiesAldousStoppingCondition`. -/
@[simp]
theorem satisfiesAldousStoppingCondition_iff {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) :
    SatisfiesAldousStoppingCondition P ℱ Y T ↔
      ∀ (τ : ∀ n, Ω n → ℝ≥0),
        (∀ n, IsStoppingTime (ℱ n) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) →
        (∀ n ω, τ n ω ≤ T) →
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ≥0, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ : ℝ≥0, θ ≤ δ →
            P n {ω | ε < |Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω|} ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Definitional equality for `SatisfiesAldousStoppingCondition`. -/
theorem satisfiesAldousStoppingCondition_def {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) :
    SatisfiesAldousStoppingCondition P ℱ Y T =
      ∀ (τ : ∀ n, Ω n → ℝ≥0),
        (∀ n, IsStoppingTime (ℱ n) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) →
        (∀ n ω, τ n ω ≤ T) →
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ≥0, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ : ℝ≥0, θ ≤ δ →
            P n {ω | ε < |Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω|} ≤ ENNReal.ofReal ε :=
  propext (satisfiesAldousStoppingCondition_iff P ℱ Y T)

/-- Equivalent formulation of `SatisfiesAldousStoppingCondition` using `WithTop ℝ≥0`-valued
stopping times bounded above by `T`. -/
theorem satisfiesAldousStoppingCondition_iff_withTop {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) :
    SatisfiesAldousStoppingCondition P ℱ Y T ↔
      ∀ (τ : ∀ n, Ω n → WithTop ℝ≥0),
        (∀ n, IsStoppingTime (ℱ n) (τ n)) →
        (∀ n ω, τ n ω ≤ (T : WithTop ℝ≥0)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ≥0, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ : ℝ≥0, θ ≤ δ →
            P n {ω | ε < |Y n (min T ((τ n ω).untopD T + θ)) ω -
              Y n ((τ n ω).untopD T) ω|} ≤ ENNReal.ofReal ε := by
  constructor
  · intro h τ hτ hτ_le ε hε
    let σ : ∀ n, Ω n → ℝ≥0 := fun n ω ↦ (τ n ω).untopD T
    have hcoe : ∀ n ω, (σ n ω : WithTop ℝ≥0) = τ n ω := fun n ω ↦ by
      have hne : τ n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le n ω)
      cases hx : τ n ω with
      | top => exact absurd hx hne
      | coe a =>
        dsimp [σ]
        rw [hx, WithTop.untopD_coe]
    have hσ : ∀ n, IsStoppingTime (ℱ n) (fun ω ↦ (σ n ω : WithTop ℝ≥0)) := fun n ↦ by
      simpa only [hcoe n] using hτ n
    have hσ_le : ∀ n ω, σ n ω ≤ T := fun n ω ↦ by
      have := hτ_le n ω
      rwa [← hcoe n ω, WithTop.coe_le_coe] at this
    exact h σ hσ hσ_le ε hε
  · intro h τ hτ hτ_le ε hε
    have hle : ∀ n ω, (τ n ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := fun n ω ↦
      WithTop.coe_le_coe.mpr (hτ_le n ω)
    simpa only [WithTop.untopD_coe] using h (fun n ω ↦ (τ n ω : WithTop ℝ≥0)) hτ hle ε hε

/-- Any time-independent process satisfies the Aldous stopping condition on every horizon. -/
theorem satisfiesAldousStoppingCondition_const {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (c : ∀ n, Ω n → ℝ) (T : ℝ≥0) :
    SatisfiesAldousStoppingCondition P ℱ (fun n _ ω ↦ c n ω) T := by
  intro τ _ _ ε hε
  refine ⟨1, one_pos, 0, fun n _ θ _ ↦ ?_⟩
  have hempty : {ω | ε < |c n ω - c n ω|} = ∅ := by
    ext ω
    simp [not_lt_of_ge hε.le]
  rw [hempty, measure_empty]
  exact zero_le

/-- Negation preserves the Aldous stopping condition. -/
theorem satisfiesAldousStoppingCondition_neg {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} {T : ℝ≥0}
    (h : SatisfiesAldousStoppingCondition P ℱ Y T) :
    SatisfiesAldousStoppingCondition P ℱ (fun n t ω ↦ -Y n t ω) T := by
  intro τ hτ hτ_le ε hε
  obtain ⟨δ, hδ, n₀, hbound⟩ := h τ hτ hτ_le ε hε
  refine ⟨δ, hδ, n₀, fun n hn θ hθ ↦ ?_⟩
  convert hbound n hn θ hθ using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [show -Y n (min T (τ n ω + θ)) ω - -Y n (τ n ω) ω =
    -(Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω) by ring, abs_neg]

/-- Adding a time-independent random shift preserves the Aldous stopping condition. -/
theorem satisfiesAldousStoppingCondition_add_const {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} {T : ℝ≥0}
    (h : SatisfiesAldousStoppingCondition P ℱ Y T) (c : ∀ n, Ω n → ℝ) :
    SatisfiesAldousStoppingCondition P ℱ (fun n t ω ↦ Y n t ω + c n ω) T := by
  intro τ hτ hτ_le ε hε
  obtain ⟨δ, hδ, n₀, hbound⟩ := h τ hτ hτ_le ε hε
  refine ⟨δ, hδ, n₀, fun n hn θ hθ ↦ ?_⟩
  convert hbound n hn θ hθ using 2
  ext ω
  simp only [Set.mem_ofPred_eq, add_sub_add_right_eq_sub]

/-- Scalar multiplication preserves the Aldous stopping condition. -/
theorem satisfiesAldousStoppingCondition_const_mul {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} {T : ℝ≥0}
    (h : SatisfiesAldousStoppingCondition P ℱ Y T) (c : ℝ) :
    SatisfiesAldousStoppingCondition P ℱ (fun n t ω ↦ c * Y n t ω) T := by
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_mul] using satisfiesAldousStoppingCondition_const P ℱ (fun _ _ ↦ 0) T
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    intro τ hτ hτ_le ε hε
    let ε' : ℝ := min (ε / |c|) ε
    have hε'_pos : 0 < ε' := lt_min (div_pos hε hc_pos) hε
    obtain ⟨δ, hδ, n₀, hbound⟩ := h τ hτ hτ_le ε' hε'_pos
    refine ⟨δ, hδ, n₀, fun n hn θ hθ ↦ ?_⟩
    have hsub : {ω | ε < |c * Y n (min T (τ n ω + θ)) ω - c * Y n (τ n ω) ω|} ⊆
        {ω | ε' < |Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← mul_sub, abs_mul] at hω
      have hdiv : ε / |c| < |Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω| :=
        (div_lt_iff₀' hc_pos).mpr hω
      exact lt_of_le_of_lt (min_le_left _ _) hdiv
    exact (measure_mono hsub).trans
      ((hbound n hn θ hθ).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

/-- A family of processes with uniformly Lipschitz paths satisfies the Aldous stopping condition
on every horizon. -/
theorem satisfiesAldousStoppingCondition_of_uniformLipschitz {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ n s t ω, |Y n s ω - Y n t ω| ≤ L * |(s : ℝ) - (t : ℝ)|) (T : ℝ≥0) :
    SatisfiesAldousStoppingCondition P ℱ Y T := by
  intro τ _ hτ_le ε hε
  have hL1 : 0 < L + 1 := by linarith
  let δ : ℝ≥0 := (ε / (L + 1)).toNNReal
  have hδ_real : (δ : ℝ) = ε / (L + 1) := Real.coe_toNNReal _ (div_nonneg hε.le hL1.le)
  have hδ_pos : 0 < δ := by
    rw [← NNReal.coe_pos, hδ_real]
    exact div_pos hε hL1
  refine ⟨δ, hδ_pos, 0, fun n _ θ hθ ↦ ?_⟩
  have hempty : {ω | ε < |Y n (min T (τ n ω + θ)) ω - Y n (τ n ω) ω|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hge : τ n ω ≤ min T (τ n ω + θ) := le_min (hτ_le n ω) le_self_add
    have hle : min T (τ n ω + θ) ≤ τ n ω + θ := min_le_right _ _
    have hdiff : |(min T (τ n ω + θ) : ℝ) - (τ n ω : ℝ)| ≤ (θ : ℝ) := by
      have hnonneg : 0 ≤ (min T (τ n ω + θ) : ℝ) - (τ n ω : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hge)
      rw [abs_of_nonneg hnonneg]
      have hle' : (min T (τ n ω + θ) : ℝ) ≤ (τ n ω : ℝ) + (θ : ℝ) := by
        have := NNReal.coe_le_coe.mpr hle
        rwa [NNReal.coe_add] at this
      linarith
    have hθ_le : (θ : ℝ) ≤ ε / (L + 1) := by
      calc (θ : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hθ
      _ = ε / (L + 1) := hδ_real
    have h1 := hlip n (min T (τ n ω + θ)) (τ n ω) ω
    have h2 : L * |(min T (τ n ω + θ) : ℝ) - (τ n ω : ℝ)| ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left (hdiff.trans hθ_le) hL
    have h3 : L * (ε / (L + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hL1]
      nlinarith
    exact h1.trans (h2.trans h3)
  rw [hempty, measure_empty]
  exact zero_le

/-- Any right-continuous real-valued process that is measurable at every fixed time is jointly
measurable in time and sample point. -/
theorem measurable_uncurry_of_isRightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℝ≥0 → Ω → ℝ} (hrc : ∀ ω, IsRightContinuous (fun t ↦ Y t ω))
    (hmeas : ∀ t, Measurable (Y t)) :
    Measurable (Function.uncurry Y) := by
  let g : ℕ → ℝ≥0 → ℕ := fun k t ↦ ⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ + 1
  let q : ℕ → ℕ → ℝ≥0 := fun k m ↦ ((m : ℝ) / (2 : ℝ) ^ k).toNNReal
  let approx : ℕ → ℝ≥0 × Ω → ℝ := fun k p ↦ Y (q k (g k p.1)) p.2
  have happrox_meas : ∀ k, Measurable (approx k) := by
    intro k
    have hg : Measurable (g k) := by
      have h1 : Measurable (fun t : ℝ≥0 ↦ (2 : ℝ) ^ k * (t : ℝ)) :=
        measurable_const.mul measurable_subtype_coe
      exact (Measurable.nat_floor h1).add measurable_const
    intro s hs
    have hpre : approx k ⁻¹' s = ⋃ m : ℕ, (g k ⁻¹' {m}) ×ˢ (Y (q k m) ⁻¹' s) := by
      ext ⟨t, ω⟩
      simp [approx]
    rw [hpre]
    refine MeasurableSet.iUnion fun m ↦ ?_
    exact (hg (MeasurableSet.singleton m)).prod (hmeas (q k m) hs)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
  have hgt : ∀ k, t < q k (g k t) := by
    intro k
    rw [← NNReal.coe_lt_coe]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have hnonneg : 0 ≤ ((g k t : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
    rw [Real.coe_toNNReal _ hnonneg, lt_div_iff₀ hpos]
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ k * (t : ℝ))
    have hg_cast : ((g k t : ℕ) : ℝ) = (⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1 := by
      simp [g]
    rw [hg_cast]
    linarith
  have htend : Tendsto (fun k ↦ q k (g k t)) atTop (𝓝[>] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hgt⟩
    rw [← NNReal.tendsto_coe]
    have hbound : ∀ k, ‖(q k (g k t) : ℝ) - (t : ℝ)‖ ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      have hnonneg : 0 ≤ ((g k t : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
      have hq_coe : (q k (g k t) : ℝ) = ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k := by
        rw [Real.coe_toNNReal _ hnonneg]
        simp [g]
      have hge : (t : ℝ) ≤ (q k (g k t) : ℝ) := (NNReal.coe_lt_coe.mpr (hgt k)).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge), hq_coe]
      have hfl : (⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * (t : ℝ) :=
        Nat.floor_le (by positivity)
      have hle : ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k - (t : ℝ) ≤
          1 / (2 : ℝ) ^ k := by
        rw [sub_le_iff_le_add, div_le_iff₀ hpos]
        have : (1 / (2 : ℝ) ^ k + (t : ℝ)) * (2 : ℝ) ^ k = 1 + (2 : ℝ) ^ k * (t : ℝ) := by
          field_simp [hpos.ne']
        linarith
      simpa [one_div, inv_pow] using hle
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm hbound hpow)
  exact (hrc ω t).tendsto.comp htend

private lemma measurable_of_isStoppingTime_coe {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable τ := by
  refine measurable_of_Iic fun a ↦ ?_
  have hset : τ ⁻¹' Set.Iic a = {ω | (τ ω : WithTop ℝ≥0) ≤ a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    exact WithTop.coe_le_coe.symm
  rw [hset]
  exact ℱ.le a _ (hτ a)

private lemma lintegral_strip_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set (ℝ × Ω)} (hS : MeasurableSet S) {r : ℝ} {C : ℝ≥0∞}
    (hbound : ∀ x ∈ Icc (0 : ℝ) r, P (Prod.mk x ⁻¹' S) ≤ C)
    (hzero : ∀ x ∉ Icc (0 : ℝ) r, ∀ ω, (x, ω) ∉ S) :
    (∫⁻ x : ℝ, ∫⁻ ω, S.indicator (1 : ℝ × Ω → ℝ≥0∞) (x, ω) ∂P ∂volume) ≤
      ENNReal.ofReal r * C := by
  have hle_fun : ∀ x : ℝ, (∫⁻ ω, S.indicator (1 : ℝ × Ω → ℝ≥0∞) (x, ω) ∂P) ≤
      (Icc (0 : ℝ) r).indicator (fun _ ↦ C) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) r
    · rw [Set.indicator_of_mem hx]
      have hslice : (fun ω ↦ S.indicator (1 : ℝ × Ω → ℝ≥0∞) (x, ω)) =
          (Prod.mk x ⁻¹' S).indicator 1 := by
        ext ω
        by_cases hmem : (x, ω) ∈ S
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show ω ∈ Prod.mk x ⁻¹' S from hmem)]
          rfl
        · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (show ω ∉ Prod.mk x ⁻¹' S from hmem)]
      have hSm : MeasurableSet (Prod.mk x ⁻¹' S) :=
        hS.preimage (measurable_const.prodMk measurable_id)
      rw [hslice, lintegral_indicator_one hSm]
      exact hbound x hx
    · rw [Set.indicator_of_notMem hx]
      have hz : ∀ ω, S.indicator (1 : ℝ × Ω → ℝ≥0∞) (x, ω) = 0 := fun ω ↦
        Set.indicator_of_notMem (hzero x hx ω) _
      simp [hz]
  calc (∫⁻ x : ℝ, ∫⁻ ω, S.indicator (1 : ℝ × Ω → ℝ≥0∞) (x, ω) ∂P ∂volume)
    _ ≤ ∫⁻ x : ℝ, (Icc (0 : ℝ) r).indicator (fun _ ↦ C) x ∂volume := lintegral_mono hle_fun
    _ = C * volume (Icc (0 : ℝ) r) := lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal r * C := by rw [Real.volume_Icc, sub_zero, mul_comm]

private lemma lintegral_slice_le_of_aldous_horizon {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {Y : ℝ≥0 → Ω → ℝ}
    (hY : Measurable (Function.uncurry Y)) {τ : Ω → ℝ≥0} (hτ_meas : Measurable τ)
    {T₁ T₂ δ : ℝ≥0} {ε' : ℝ} (hδ_pos : 0 < δ) (hε'_pos : 0 < ε') (h2δ : 2 * δ ≤ T₂ - T₁)
    (hT₁_le : T₁ ≤ T₂) (hτ_le : ∀ ω, τ ω ≤ T₁)
    (hA_bound : ∀ u : ℝ≥0, u ≤ δ →
      P {ω | ε' < |Y (min T₂ (T₁ + u)) ω - Y T₁ ω|} ≤ ENNReal.ofReal ε')
    (hB_bound : ∀ v : ℝ≥0, v ≤ 2 * δ →
      P {ω | ε' < |Y (min T₂ (τ ω + v)) ω - Y (τ ω) ω|} ≤ ENNReal.ofReal ε')
    {θ : ℝ≥0} (hθ : θ ≤ δ) :
    P {ω | T₁ < τ ω + θ ∧ 4 * ε' < |Y T₁ ω - Y (τ ω) ω|} ≤ 3 * ENNReal.ofReal ε' := by
  let E₂ : Set Ω := {ω | T₁ < τ ω + θ ∧ 4 * ε' < |Y T₁ ω - Y (τ ω) ω|}
  let A : Set (ℝ × Ω) :=
    {p | p.1 ∈ Icc (0 : ℝ) (δ : ℝ) ∧ ε' < |Y (T₁ + p.1.toNNReal) p.2 - Y T₁ p.2|}
  let B : Set (ℝ × Ω) :=
    {p | p.1 ∈ Icc (0 : ℝ) (2 * (δ : ℝ)) ∧ ε' < |Y (τ p.2 + p.1.toNNReal) p.2 - Y (τ p.2) p.2|}
  have hY_T₁ : Measurable (Y T₁) := hY.comp (measurable_const.prodMk measurable_id)
  have hY_τ : Measurable (fun ω ↦ Y (τ ω) ω) := hY.comp (hτ_meas.prodMk measurable_id)
  have hE₂_meas : MeasurableSet E₂ :=
    (measurableSet_lt measurable_const (hτ_meas.add measurable_const)).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY_T₁.sub hY_τ)))
  have hA_meas : MeasurableSet A :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((hY.comp ((measurable_const.add
          (continuous_real_toNNReal.measurable.comp measurable_fst)).prodMk measurable_snd)).sub
          (hY_T₁.comp measurable_snd))))
  have hB_meas : MeasurableSet B :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((hY.comp (((hτ_meas.comp measurable_snd).add
          (continuous_real_toNNReal.measurable.comp measurable_fst)).prodMk measurable_snd)).sub
          (hY_τ.comp measurable_snd))))
  have hA_ind : Measurable (A.indicator (1 : ℝ × Ω → ℝ≥0∞)) :=
    measurable_const.indicator hA_meas
  have hB_ind : Measurable (B.indicator (1 : ℝ × Ω → ℝ≥0∞)) :=
    measurable_const.indicator hB_meas
  have hpt : ∀ ω, ENNReal.ofReal (δ : ℝ) * E₂.indicator (1 : Ω → ℝ≥0∞) ω ≤
      (∫⁻ u : ℝ, A.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω) ∂volume) +
      (∫⁻ v : ℝ, B.indicator (1 : ℝ × Ω → ℝ≥0∞) (v, ω) ∂volume) := by
    intro ω
    by_cases hω : ω ∈ E₂
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hvol : ENNReal.ofReal (δ : ℝ) =
          ∫⁻ u : ℝ in Icc (0 : ℝ) (δ : ℝ), (1 : ℝ≥0∞) ∂volume := by
        rw [setLIntegral_one, Real.volume_Icc, sub_zero]
      rw [hvol]
      let c : ℝ := (T₁ : ℝ) - (τ ω : ℝ)
      have hc_nonneg : 0 ≤ c := sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ_le ω))
      have hc_le : c ≤ (δ : ℝ) := by
        have hlt : (T₁ : ℝ) < (τ ω : ℝ) + (θ : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hω.1
          rwa [NNReal.coe_add] at this
        have hθ' : (θ : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hθ
        linarith
      have hshift : (∫⁻ v : ℝ, B.indicator (1 : ℝ × Ω → ℝ≥0∞) (v, ω) ∂volume) =
          ∫⁻ u : ℝ, B.indicator (1 : ℝ × Ω → ℝ≥0∞) (u + c, ω) ∂volume :=
        (MeasureTheory.lintegral_add_right_eq_self
          (fun u : ℝ ↦ B.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω)) c).symm
      have hA_slice : Measurable (fun u : ℝ ↦ A.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω)) :=
        hA_ind.comp (measurable_id.prodMk measurable_const)
      rw [hshift, ← lintegral_add_left hA_slice]
      refine (setLIntegral_le_lintegral (Icc (0 : ℝ) (δ : ℝ)) _).trans' ?_
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun u hu ↦ ?_)
      have hv_mem : u + c ∈ Icc (0 : ℝ) (2 * (δ : ℝ)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have htime_eq : τ ω + (u + c).toNNReal = T₁ + u.toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ hv_mem.1,
          Real.coe_toNNReal _ hu.1]
        dsimp [c]
        ring
      have htri : |Y T₁ ω - Y (τ ω) ω| ≤
          |Y (T₁ + u.toNNReal) ω - Y T₁ ω| + |Y (τ ω + (u + c).toNNReal) ω - Y (τ ω) ω| := by
        rw [htime_eq]
        have := abs_sub_le (Y T₁ ω) (Y (T₁ + u.toNNReal) ω) (Y (τ ω) ω)
        rw [abs_sub_comm (Y T₁ ω) (Y (T₁ + u.toNNReal) ω)] at this
        exact this
      have hor : ε' < |Y (T₁ + u.toNNReal) ω - Y T₁ ω| ∨
          ε' < |Y (τ ω + (u + c).toNNReal) ω - Y (τ ω) ω| := by
        by_contra hnot
        push Not at hnot
        linarith [hω.2]
      rcases hor with hA_in | hB_in
      · simp only [Set.indicator_of_mem (show (u, ω) ∈ A from ⟨hu, hA_in⟩), Pi.one_apply]
        exact le_self_add
      · simp only [Set.indicator_of_mem (show (u + c, ω) ∈ B from ⟨hv_mem, hB_in⟩), Pi.one_apply]
        exact le_add_self
    · simp only [Set.indicator_of_notMem hω, mul_zero]
      exact zero_le
  have h1 := lintegral_mono (μ := P) hpt
  have hE₂_ind : Measurable (E₂.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hE₂_meas
  rw [lintegral_const_mul _ hE₂_ind, lintegral_indicator_one hE₂_meas,
    lintegral_add_left (Measurable.lintegral_prod_left' hA_ind)] at h1
  have hswapA : (∫⁻ ω, ∫⁻ u : ℝ, A.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω) ∂volume ∂P) =
      ∫⁻ u : ℝ, ∫⁻ ω, A.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω) ∂P ∂volume :=
    (lintegral_lintegral_swap (μ := volume) (ν := P)
      (f := fun u ω ↦ A.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω)) hA_ind.aemeasurable).symm
  have hswapB : (∫⁻ ω, ∫⁻ v : ℝ, B.indicator (1 : ℝ × Ω → ℝ≥0∞) (v, ω) ∂volume ∂P) =
      ∫⁻ v : ℝ, ∫⁻ ω, B.indicator (1 : ℝ × Ω → ℝ≥0∞) (v, ω) ∂P ∂volume :=
    (lintegral_lintegral_swap (μ := volume) (ν := P)
      (f := fun v ω ↦ B.indicator (1 : ℝ × Ω → ℝ≥0∞) (v, ω)) hB_ind.aemeasurable).symm
  have hA_int : (∫⁻ u : ℝ, ∫⁻ ω, A.indicator (1 : ℝ × Ω → ℝ≥0∞) (u, ω) ∂P ∂volume) ≤
      ENNReal.ofReal (δ : ℝ) * ENNReal.ofReal ε' := by
    refine lintegral_strip_le hA_meas (fun u hu ↦ ?_) (fun u hu _ h ↦ hu h.1)
    have hpre : Prod.mk u ⁻¹' A = {ω | ε' < |Y (T₁ + u.toNNReal) ω - Y T₁ ω|} := by
      ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
    rw [hpre]
    have hu_le : u.toNNReal ≤ δ := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hmin : min T₂ (T₁ + u.toNNReal) = T₁ + u.toNNReal := by
      apply min_eq_right
      calc T₁ + u.toNNReal ≤ T₁ + δ := add_le_add_right hu_le T₁
      _ ≤ T₁ + 2 * δ := add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) T₁
      _ ≤ T₁ + (T₂ - T₁) := add_le_add_right h2δ T₁
      _ = T₂ := add_tsub_cancel_of_le hT₁_le
    simpa only [hmin] using hA_bound u.toNNReal hu_le
  have hB_int : (∫⁻ v : ℝ, ∫⁻ ω, B.indicator (1 : ℝ × Ω → ℝ≥0∞) (v, ω) ∂P ∂volume) ≤
      2 * ENNReal.ofReal (δ : ℝ) * ENNReal.ofReal ε' := by
    have hstep := lintegral_strip_le (P := P) (C := ENNReal.ofReal ε') hB_meas
      (fun v hv ↦ ?_) (fun v hv _ h ↦ hv h.1)
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at hstep
      exact hstep
    · have hpre : Prod.mk v ⁻¹' B = {ω | ε' < |Y (τ ω + v.toNNReal) ω - Y (τ ω) ω|} := by
        ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv, h⟩⟩
      rw [hpre]
      have hv_le : v.toNNReal ≤ 2 * δ := by
        rw [Real.toNNReal_le_iff_le_coe]
        simpa [NNReal.coe_mul] using hv.2
      have hmin : ∀ ω, min T₂ (τ ω + v.toNNReal) = τ ω + v.toNNReal := fun ω ↦ by
        apply min_eq_right
        calc τ ω + v.toNNReal ≤ T₁ + 2 * δ := add_le_add (hτ_le ω) hv_le
        _ ≤ T₁ + (T₂ - T₁) := add_le_add_right h2δ T₁
        _ = T₂ := add_tsub_cancel_of_le hT₁_le
      simpa only [hmin] using hB_bound v.toNNReal hv_le
  have hmul : ENNReal.ofReal (δ : ℝ) * P E₂ ≤
      ENNReal.ofReal (δ : ℝ) * (3 * ENNReal.ofReal ε') := by
    calc ENNReal.ofReal (δ : ℝ) * P E₂
      _ ≤ ENNReal.ofReal (δ : ℝ) * ENNReal.ofReal ε' +
          2 * ENNReal.ofReal (δ : ℝ) * ENNReal.ofReal ε' := by
        rw [hswapA, hswapB] at h1
        exact h1.trans (add_le_add hA_int hB_int)
      _ = ENNReal.ofReal (δ : ℝ) * (3 * ENNReal.ofReal ε') := by ring
  have hδ_ne_zero : ENNReal.ofReal (δ : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr hδ_pos)).ne'
  exact (ENNReal.mul_le_mul_iff_right hδ_ne_zero ENNReal.ofReal_ne_top).mp hmul

/-- Horizon monotonicity of the Aldous stopping condition for jointly measurable processes on
`σ`-finite measure spaces: if the condition holds on `[0, T₂]` and `T₁ ≤ T₂`, then it holds on
`[0, T₁]`. -/
theorem satisfiesAldousStoppingCondition_mono_horizon {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, SigmaFinite (P n)]
    {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} (hY : ∀ n, Measurable (Function.uncurry (Y n)))
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (h : SatisfiesAldousStoppingCondition P ℱ Y T₂) :
    SatisfiesAldousStoppingCondition P ℱ Y T₁ := by
  rcases hT.eq_or_lt with rfl | hT_lt
  · exact h
  · intro τ hτ hτ_le ε hε
    let ε' : ℝ := ε / 4
    have hε'_pos : 0 < ε' := by positivity
    have hτ_le₂ : ∀ n ω, τ n ω ≤ T₂ := fun n ω ↦ (hτ_le n ω).trans hT_lt.le
    obtain ⟨δ₁, hδ₁, n₁, hbound₁⟩ := h τ hτ hτ_le₂ ε' hε'_pos
    obtain ⟨δ₂, hδ₂, n₂, hbound₂⟩ := h (fun _ _ ↦ T₁)
      (fun n ↦ isStoppingTime_const (ℱ n) T₁) (fun _ _ ↦ hT_lt.le) ε' hε'_pos
    let δ : ℝ≥0 := min (min (δ₁ / 2) δ₂) ((T₂ - T₁) / 2)
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min (half_pos hδ₁) hδ₂) (half_pos (tsub_pos_of_lt hT_lt))
    refine ⟨δ, hδ_pos, max n₁ n₂, fun n hn θ hθ ↦ ?_⟩
    have hn₁ : n₁ ≤ n := le_of_max_le_left hn
    have hn₂ : n₂ ≤ n := le_of_max_le_right hn
    let E₁ : Set (Ω n) :=
      {ω | τ n ω + θ ≤ T₁ ∧ ε < |Y n (min T₁ (τ n ω + θ)) ω - Y n (τ n ω) ω|}
    let E₂ : Set (Ω n) := {ω | T₁ < τ n ω + θ ∧ 4 * ε' < |Y n T₁ ω - Y n (τ n ω) ω|}
    have hcover : {ω | ε < |Y n (min T₁ (τ n ω + θ)) ω - Y n (τ n ω) ω|} ⊆ E₁ ∪ E₂ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_cases hle : τ n ω + θ ≤ T₁
      · exact Or.inl ⟨hle, hω⟩
      · push Not at hle
        refine Or.inr ⟨hle, ?_⟩
        rw [min_eq_left hle.le] at hω
        have h4ε : 4 * ε' = ε := by dsimp [ε']; ring
        rwa [h4ε]
    have hE₁ : P n E₁ ≤ ENNReal.ofReal ε' := by
      have hsub : E₁ ⊆ {ω | ε' < |Y n (min T₂ (τ n ω + θ)) ω - Y n (τ n ω) ω|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq]
        have h1 : min T₁ (τ n ω + θ) = τ n ω + θ := min_eq_right hω.1
        have h2 : min T₂ (τ n ω + θ) = τ n ω + θ := min_eq_right (hω.1.trans hT_lt.le)
        have hlt : ε' < ε := by dsimp [ε']; linarith
        simpa only [h1, h2] using hlt.trans hω.2
      have hθ₁ : θ ≤ δ₁ := by
        calc θ ≤ δ := hθ
        _ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        _ ≤ δ₁ := half_le_self zero_le
      exact (measure_mono hsub).trans (hbound₁ n hn₁ θ hθ₁)
    have h2δ_le_sub : 2 * δ ≤ T₂ - T₁ := by
      have hle : δ ≤ (T₂ - T₁) / 2 := min_le_right _ _
      calc 2 * δ ≤ 2 * ((T₂ - T₁) / 2) := mul_le_mul_right hle 2
      _ = T₂ - T₁ := mul_div_cancel₀ _ (by norm_num)
    have h2δ_le_δ₁ : 2 * δ ≤ δ₁ := by
      have hle : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      calc 2 * δ ≤ 2 * (δ₁ / 2) := mul_le_mul_right hle 2
      _ = δ₁ := mul_div_cancel₀ _ (by norm_num)
    have hδ_le_δ₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hE₂ : P n E₂ ≤ 3 * ENNReal.ofReal ε' :=
      lintegral_slice_le_of_aldous_horizon (hY n) (measurable_of_isStoppingTime_coe (hτ n))
        hδ_pos hε'_pos h2δ_le_sub hT_lt.le (hτ_le n)
        (fun u hu ↦ hbound₂ n hn₂ u (hu.trans hδ_le_δ₂))
        (fun v hv ↦ hbound₁ n hn₁ v (hv.trans h2δ_le_δ₁))
        hθ
    calc P n {ω | ε < |Y n (min T₁ (τ n ω + θ)) ω - Y n (τ n ω) ω|}
      _ ≤ P n (E₁ ∪ E₂) := measure_mono hcover
      _ ≤ P n E₁ + P n E₂ := measure_union_le E₁ E₂
      _ ≤ ENNReal.ofReal ε' + 3 * ENNReal.ofReal ε' := add_le_add hE₁ hE₂
      _ = ENNReal.ofReal ε := by
        have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal ε' = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          dsimp [ε']
          ring
        calc ENNReal.ofReal ε' + 3 * ENNReal.ofReal ε'
          _ = 4 * ENNReal.ofReal ε' := by ring
          _ = ENNReal.ofReal ε := h4

end AldousStoppingCondition

section AldousRebolledoCriterion

/-- A sequence of real-valued processes `Y n : ℝ≥0 → Ω n → ℝ` satisfies the Aldous--Rebolledo
tightness criterion on `[0, T]` with respect to `(P, ℱ)` if every sample path is c\`adl\`ag,
every fixed-time marginal `(Y n t)_{n ∈ ℕ}` for `t ≤ T` is tight, and `Y` satisfies the Aldous
stopping condition on `[0, T]`. -/
def SatisfiesAldousRebolledoCriterion {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) : Prop :=
  (∀ n ω, IsCadlag (fun t ↦ Y n t ω)) ∧
    (∀ t : ℝ≥0, t ≤ T → IsSequenceTight P (fun n ↦ Y n t)) ∧
    SatisfiesAldousStoppingCondition P ℱ Y T

/-- Unfolding equivalence for `SatisfiesAldousRebolledoCriterion`. -/
@[simp]
theorem satisfiesAldousRebolledoCriterion_iff {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) :
    SatisfiesAldousRebolledoCriterion P ℱ Y T ↔
      (∀ n ω, IsCadlag (fun t ↦ Y n t ω)) ∧
        (∀ t : ℝ≥0, t ≤ T → IsSequenceTight P (fun n ↦ Y n t)) ∧
        SatisfiesAldousStoppingCondition P ℱ Y T :=
  Iff.rfl

/-- Definitional equality for `SatisfiesAldousRebolledoCriterion`. -/
theorem satisfiesAldousRebolledoCriterion_def {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (Y : ∀ n, ℝ≥0 → Ω n → ℝ) (T : ℝ≥0) :
    SatisfiesAldousRebolledoCriterion P ℱ Y T =
      ((∀ n ω, IsCadlag (fun t ↦ Y n t ω)) ∧
        (∀ t : ℝ≥0, t ≤ T → IsSequenceTight P (fun n ↦ Y n t)) ∧
        SatisfiesAldousStoppingCondition P ℱ Y T) :=
  propext (satisfiesAldousRebolledoCriterion_iff P ℱ Y T)

/-- Negation preserves the Aldous--Rebolledo criterion for almost everywhere measurable
processes. -/
theorem satisfiesAldousRebolledoCriterion_neg {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} {T : ℝ≥0}
    (h : SatisfiesAldousRebolledoCriterion P ℱ Y T)
    (hmeas : ∀ t ≤ T, ∀ n, AEMeasurable (Y n t) (P n)) :
    SatisfiesAldousRebolledoCriterion P ℱ (fun n t ω ↦ -Y n t ω) T := by
  refine ⟨fun n ω ↦ (h.1 n ω).continuous_comp continuous_neg, fun t ht ↦ ?_,
    satisfiesAldousStoppingCondition_neg h.2.2⟩
  exact (h.2.1 t ht).comp_continuous (hmeas t ht) continuous_neg

/-- Scalar multiplication preserves the Aldous--Rebolledo criterion for almost everywhere
measurable processes. -/
theorem satisfiesAldousRebolledoCriterion_const_mul {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} {T : ℝ≥0}
    (h : SatisfiesAldousRebolledoCriterion P ℱ Y T) (c : ℝ)
    (hmeas : ∀ t ≤ T, ∀ n, AEMeasurable (Y n t) (P n)) :
    SatisfiesAldousRebolledoCriterion P ℱ (fun n t ω ↦ c * Y n t ω) T := by
  refine ⟨fun n ω ↦ (h.1 n ω).continuous_comp (continuous_const_mul c), fun t ht ↦ ?_,
    satisfiesAldousStoppingCondition_const_mul h.2.2 c⟩
  exact (h.2.1 t ht).comp_continuous (hmeas t ht) (continuous_const_mul c)

/-- Horizon monotonicity of the Aldous--Rebolledo criterion on `σ`-finite measure spaces for
processes measurable at each fixed time. -/
theorem satisfiesAldousRebolledoCriterion_mono_horizon {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, SigmaFinite (P n)]
    {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {Y : ∀ n, ℝ≥0 → Ω n → ℝ} (hmeas : ∀ n t, Measurable (Y n t))
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (h : SatisfiesAldousRebolledoCriterion P ℱ Y T₂) :
    SatisfiesAldousRebolledoCriterion P ℱ Y T₁ :=
  ⟨h.1, fun t ht ↦ h.2.1 t (ht.trans hT),
    satisfiesAldousStoppingCondition_mono_horizon
      (fun n ↦ measurable_uncurry_of_isRightContinuous (fun ω ↦ (h.1 n ω).isRightContinuous)
        (hmeas n))
      hT h.2.2⟩

end AldousRebolledoCriterion

section Witnesses

/-- Positive witness: the identically zero process on the unit probability space satisfies the
Aldous--Rebolledo criterion on every horizon `T`. -/
theorem satisfiesAldousRebolledoCriterion_const_zero (T : ℝ≥0) :
    SatisfiesAldousRebolledoCriterion
      (Ω := fun _ ↦ PUnit) (mΩ := fun _ ↦ inferInstance)
      (fun _ ↦ Measure.dirac PUnit.unit)
      (fun _ ↦ Filtration.const ℝ≥0 (⊤ : MeasurableSpace PUnit) le_rfl)
      (fun _ _ _ ↦ (0 : ℝ)) T :=
  ⟨fun _ _ ↦ IsCadlag.const,
    fun _ _ ↦ isSequenceTight_const _ 0,
    satisfiesAldousStoppingCondition_const _ _ (fun _ _ ↦ 0) T⟩

/-- Positive non-degenerate witness: deterministic uniformly Lipschitz linear paths
`Y n t ω = L * t` satisfy the Aldous--Rebolledo criterion on every horizon `T` for any sequence
of filtered measure spaces. -/
theorem satisfiesAldousRebolledoCriterion_uniformLipschitz {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (L : ℝ) (T : ℝ≥0) :
    SatisfiesAldousRebolledoCriterion P ℱ (fun _ t _ ↦ L * (t : ℝ)) T := by
  refine ⟨fun _ _ ↦ (continuous_const.mul continuous_subtype_val).isCadlag,
    fun t _ ↦ isSequenceTight_const P (L * (t : ℝ)), ?_⟩
  refine satisfiesAldousStoppingCondition_of_uniformLipschitz P ℱ (abs_nonneg L) ?_ T
  intro _ s t _
  rw [← mul_sub, abs_mul]

/-- Negative witness: the diverging deterministic sequence `X n () = n` on `PUnit` with Dirac
probability measure fails sequential tightness on `ℝ`. -/
theorem not_isSequenceTight_nat_dirac :
    ¬ IsSequenceTight (Ω := fun _ ↦ PUnit) (fun _ ↦ Measure.dirac PUnit.unit)
        (fun n _ ↦ (n : ℝ)) := by
  rw [isSequenceTight_iff_exists_isCompact]
  intro h
  obtain ⟨K, hK, hbound⟩ := h (1 / 2) (by norm_num)
  obtain ⟨B, hB⟩ := hK.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hnotmem : (n : ℝ) ∉ K := fun hmem ↦ not_lt_of_ge (hB hmem) hn
  have hmeas : (Measure.dirac PUnit.unit).map (fun _ : PUnit ↦ (n : ℝ)) Kᶜ = 1 := by
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem hnotmem]
  have hle := hbound n
  rw [hmeas] at hle
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact not_lt_of_ge hle hlt

/-- The deterministic accelerating unit-step path jumping at `1 / (n + 2)` is c\`adl\`ag. -/
theorem isCadlag_acceleratingJump (n : ℕ) :
    IsCadlag (fun t : ℝ≥0 ↦ if (1 / ((n : ℝ≥0) + 2)) ≤ t then (1 : ℝ) else 0) := by
  have hpos : (0 : ℝ≥0) < (n : ℝ≥0) + 2 := by positivity
  let φ : ℝ≥0 → ℝ≥0 := fun t ↦ ((n : ℝ≥0) + 2) * t
  have hφ_cont : Continuous φ := continuous_const.mul continuous_id
  have hφ_mono : StrictMono φ := fun a b hab ↦ mul_lt_mul_of_pos_left hab hpos
  have hcomp := isCadlag_comp_continuous_strictMono isCadlag_indicator_Ici_one hφ_cont hφ_mono
  convert hcomp using 1
  ext t
  simp only [Function.comp_apply, φ]
  have hiff : (1 / ((n : ℝ≥0) + 2)) ≤ t ↔ 1 ≤ ((n : ℝ≥0) + 2) * t := by
    rw [div_le_iff₀ hpos, mul_comm]
  simp only [hiff]

/-- Negative witness: the sequence of deterministic c\`adl\`ag jumps at times `1 / (n + 2)` fails
the Aldous stopping condition on `[0, 1]` (detected at the constant stopping time `τ n = 0` and
threshold `ε = 1 / 2`). -/
theorem not_satisfiesAldousStoppingCondition_acceleratingJump :
    ¬ SatisfiesAldousStoppingCondition
        (Ω := fun _ ↦ PUnit) (mΩ := fun _ ↦ inferInstance)
        (fun _ ↦ Measure.dirac PUnit.unit)
        (fun _ ↦ Filtration.const ℝ≥0 (⊤ : MeasurableSpace PUnit) le_rfl)
        (fun n t _ ↦ if (1 / ((n : ℝ≥0) + 2)) ≤ t then (1 : ℝ) else 0) 1 := by
  intro h
  obtain ⟨δ, hδ, n₀, hbound⟩ := h (fun _ _ ↦ 0)
    (fun _ ↦ isStoppingTime_const _ 0) (fun _ _ ↦ zero_le) (1 / 2) (by norm_num)
  let θ : ℝ≥0 := min δ 1
  have hθ_pos : 0 < θ := lt_min hδ one_pos
  have hθ_le_δ : θ ≤ δ := min_le_left _ _
  have hθ_le_one : θ ≤ 1 := min_le_right _ _
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (θ : ℝ))
  let n : ℕ := max n₀ k
  have hn₀ : n₀ ≤ n := le_max_left _ _
  have hjump : (1 / ((n : ℝ≥0) + 2)) ≤ θ := by
    have hpos_n : (0 : ℝ≥0) < (n : ℝ≥0) + 2 := by positivity
    rw [div_le_iff₀ hpos_n, ← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat]
    have hθ_real_pos : (0 : ℝ) < (θ : ℝ) := NNReal.coe_pos.mpr hθ_pos
    have h1 : 1 ≤ (k : ℝ) * (θ : ℝ) := (div_le_iff₀ hθ_real_pos).mp hk
    have hkn : (k : ℝ) ≤ (n : ℝ) + 2 := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right n₀ k)
      linarith
    have h2 : (k : ℝ) * (θ : ℝ) ≤ ((n : ℝ) + 2) * (θ : ℝ) :=
      mul_le_mul_of_nonneg_right hkn hθ_real_pos.le
    linarith
  have hnot0 : ¬ (1 / ((n : ℝ≥0) + 2)) ≤ (0 : ℝ≥0) := by
    rw [not_le]
    exact div_pos one_pos (by positivity)
  have hset : {ω : PUnit | (1 / 2 : ℝ) <
      |(if (1 / ((n : ℝ≥0) + 2)) ≤ min 1 (0 + θ) then (1 : ℝ) else 0) -
       (if (1 / ((n : ℝ≥0) + 2)) ≤ (0 : ℝ≥0) then (1 : ℝ) else 0)|} = Set.univ := by
    ext ω
    simp only [zero_add, min_eq_right hθ_le_one, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hjump h'),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnot0)]
    norm_num
  have hle := hbound n hn₀ θ hθ_le_δ
  rw [hset, measure_univ] at hle
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
  exact not_lt_of_ge hle hlt

/-- Negative witness: the accelerating jump sequence has c\`adl\`ag paths and tight marginals, yet
fails the Aldous--Rebolledo criterion on `[0, 1]`. -/
theorem not_satisfiesAldousRebolledoCriterion_acceleratingJump :
    ¬ SatisfiesAldousRebolledoCriterion
        (Ω := fun _ ↦ PUnit) (mΩ := fun _ ↦ inferInstance)
        (fun _ ↦ Measure.dirac PUnit.unit)
        (fun _ ↦ Filtration.const ℝ≥0 (⊤ : MeasurableSpace PUnit) le_rfl)
        (fun n t _ ↦ if (1 / ((n : ℝ≥0) + 2)) ≤ t then (1 : ℝ) else 0) 1 :=
  fun h ↦ not_satisfiesAldousStoppingCondition_acceleratingJump h.2.2

end Witnesses

end ProbabilityTheory
