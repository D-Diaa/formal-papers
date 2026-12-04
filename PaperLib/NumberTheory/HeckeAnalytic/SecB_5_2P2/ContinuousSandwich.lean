module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Continuous Sandwich Approximation for Bounded a.e.-Continuous Functions

This module develops continuous upper and lower envelopes on compact metric spaces for bounded
functions that are continuous almost everywhere with respect to a finite Borel measure `μ`
(`MeasureTheory.IsCompactRiemannIntegrable`).

For any bounded real-valued function `u : X → ℝ` on a metric space `X` that is continuous
`μ`-almost everywhere with respect to a finite Borel measure `μ`, and any `ε > 0`, there exist
continuous functions `g, h : C(X, ℝ)` with `g ≤ u ≤ h` pointwise on `X` and
`∫ x, (h x - g x) ∂μ < ε` (`MeasureTheory.exists_continuous_sandwich_of_ae_continuousAt`).
Moreover, every bounded `μ`-a.e.-continuous function on a metric space is automatically
`AEStronglyMeasurable` and `Integrable` against any finite Borel measure `μ`. We also establish
the indicator-function criterion for sets with `μ`-null frontier
(`MeasureTheory.ae_continuousAt_indicator_of_measure_frontier_eq_zero`), the real/imaginary
splitting characterization for complex-valued functions
(`MeasureTheory.isCompactRiemannIntegrable_complex_iff`), and the abstract transfer of asymptotic
averaging convergence from `C(X, ℝ)` to bounded `μ`-a.e.-continuous functions
(`MeasureTheory.tendsto_of_forall_continuousMap_tendsto`).

## Main declarations

* `MeasureTheory.IsCompactRiemannIntegrable`: boundedness + `μ`-a.e. continuity on a topological
  measure space for functions into any normed additive commutative group.
* `MeasureTheory.isCompactRiemannIntegrable_complex_iff`: complex-valued functions are compact
  Riemann integrable iff both their real and imaginary parts are.
* `MeasureTheory.IsCompactRiemannIntegrable.aestronglyMeasurable`,
  `MeasureTheory.IsCompactRiemannIntegrable.integrable_of_metric`: automatic `AEStronglyMeasurable`
  and `Integrable` properties on metric spaces via Baire Lipschitz envelopes.
* `MeasureTheory.exists_continuous_sandwich_of_ae_continuousAt`: continuous two-sided
  `L¹(μ)`-approximation of bounded `μ`-a.e.-continuous real functions on a metric space.
* `MeasureTheory.ae_continuousAt_indicator_of_measure_frontier_eq_zero`: indicator functions of
  sets with `μ`-null frontier are `μ`-a.e. continuous.
* `MeasureTheory.tendsto_of_forall_continuousMap_tendsto`: abstract propagation of limits of
  monotone averaging functionals from `C(X, ℝ)` to bounded `μ`-a.e.-continuous functions.

## Source correspondence

Corresponds to the continuous-approximation reduction lemma (Lemma B.5.2.2) and its propagation
to real- and complex-valued Riemann-integrable functions and null-frontier indicators in
Section B.5.2.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace MeasureTheory

section Defs

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]

/-- A function `u : X → E` on a topological measure space `(X, μ)` into a normed group `E` is
compact Riemann integrable (in the Lebesgue-criterion sense) if it is bounded and continuous
`μ`-almost everywhere. -/
def IsCompactRiemannIntegrable (u : X → E) (μ : Measure X) : Prop :=
  (∃ C : ℝ, ∀ x : X, ‖u x‖ ≤ C) ∧ ∀ᵐ x ∂μ, ContinuousAt u x

/-- Definitional equality unfolding `MeasureTheory.IsCompactRiemannIntegrable`. -/
lemma isCompactRiemannIntegrable_def (u : X → E) (μ : Measure X) :
    IsCompactRiemannIntegrable u μ =
      ((∃ C : ℝ, ∀ x : X, ‖u x‖ ≤ C) ∧ ∀ᵐ x ∂μ, ContinuousAt u x) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsCompactRiemannIntegrable`. -/
@[simp, grind =]
lemma isCompactRiemannIntegrable_iff {u : X → E} {μ : Measure X} :
    IsCompactRiemannIntegrable u μ ↔
      (∃ C : ℝ, ∀ x : X, ‖u x‖ ≤ C) ∧ ∀ᵐ x ∂μ, ContinuousAt u x :=
  Iff.rfl

/-- Every continuous function on a compact space into a normed group is
`MeasureTheory.IsCompactRiemannIntegrable` with respect to any measure `μ`. -/
theorem isCompactRiemannIntegrable_of_continuous [CompactSpace X] (u : C(X, E)) (μ : Measure X) :
    IsCompactRiemannIntegrable u μ :=
  ⟨⟨‖u‖, fun x ↦ u.norm_coe_le_norm x⟩, Eventually.of_forall fun _ ↦ u.continuous.continuousAt⟩

/-- Every `AEStronglyMeasurable` `IsCompactRiemannIntegrable` function is `Integrable` with
respect to a finite measure. -/
theorem IsCompactRiemannIntegrable.integrable {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → E} (hu : IsCompactRiemannIntegrable u μ) (hm : AEStronglyMeasurable u μ) :
    Integrable u μ := by
  obtain ⟨⟨C, hC⟩, -⟩ := hu
  exact Integrable.mono' (integrable_const C) hm (Eventually.of_forall hC)

end Defs

section RealAndComplexDefs

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Every indicator function of a set with `μ`-null frontier is `μ`-almost everywhere
continuous. -/
theorem ae_continuousAt_indicator_of_measure_frontier_eq_zero {μ : Measure X} {s : Set X}
    (hs : μ (frontier s) = 0) :
    ∀ᵐ x ∂μ, ContinuousAt (s.indicator (fun _ : X ↦ (1 : ℝ))) x := by
  have hmem : ∀ x, x ∉ frontier s → ContinuousAt (s.indicator (fun _ : X ↦ (1 : ℝ))) x := by
    intro x hx
    by_cases hxs : x ∈ s
    · have hxi : x ∈ interior s := by
        by_contra hni
        exact hx ⟨subset_closure hxs, hni⟩
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [isOpen_interior.mem_nhds hxi] with y hy
      simp [interior_subset hy]
    · have hxe : x ∈ interior sᶜ := by
        by_contra hne
        have hcl : x ∈ closure s := by
          rw [interior_compl] at hne
          exact not_not.mp hne
        exact hx ⟨hcl, fun hi ↦ hxs (interior_subset hi)⟩
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_interior.mem_nhds hxe] with y hy
      have hys : y ∉ s := interior_subset hy
      simp [hys]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hs
  by_contra hnf
  exact hx (hmem x hnf)

/-- The indicator function of a set with `μ`-null frontier is `IsCompactRiemannIntegrable`. -/
theorem isCompactRiemannIntegrable_indicator_of_measure_frontier_eq_zero {μ : Measure X}
    {s : Set X} (hs : μ (frontier s) = 0) :
    IsCompactRiemannIntegrable (s.indicator (fun _ : X ↦ (1 : ℝ))) μ := by
  refine ⟨⟨1, fun x ↦ ?_⟩, ae_continuousAt_indicator_of_measure_frontier_eq_zero hs⟩
  by_cases hx : x ∈ s <;> simp [hx]

/-- A complex-valued function is `IsCompactRiemannIntegrable` if and only if both its real and
imaginary parts are `IsCompactRiemannIntegrable`. -/
theorem isCompactRiemannIntegrable_complex_iff {u : X → ℂ} {μ : Measure X} :
    IsCompactRiemannIntegrable u μ ↔
      IsCompactRiemannIntegrable (fun x ↦ (u x).re) μ ∧
      IsCompactRiemannIntegrable (fun x ↦ (u x).im) μ := by
  constructor
  · rintro ⟨⟨C, hC⟩, hae⟩
    refine ⟨⟨⟨C, fun x ↦ ?_⟩, ?_⟩, ⟨⟨C, fun x ↦ ?_⟩, ?_⟩⟩
    · simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (u x)).trans (hC x)
    · filter_upwards [hae] with x hx
      exact Complex.continuous_re.continuousAt.comp hx
    · simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (u x)).trans (hC x)
    · filter_upwards [hae] with x hx
      exact Complex.continuous_im.continuousAt.comp hx
  · rintro ⟨⟨⟨Cr, hCr⟩, hae_re⟩, ⟨⟨Ci, hCi⟩, hae_im⟩⟩
    refine ⟨⟨|Cr| + |Ci|, fun x ↦ ?_⟩, ?_⟩
    · calc ‖u x‖ ≤ |(u x).re| + |(u x).im| := Complex.norm_le_abs_re_add_abs_im (u x)
        _ ≤ Cr + Ci := add_le_add
          (by simpa [Real.norm_eq_abs] using hCr x) (by simpa [Real.norm_eq_abs] using hCi x)
        _ ≤ |Cr| + |Ci| := add_le_add (le_abs_self Cr) (le_abs_self Ci)
    · filter_upwards [hae_re, hae_im] with x hre him
      have hcomb : ContinuousAt (fun y ↦ ((u y).re : ℂ) + ((u y).im : ℂ) * Complex.I) x :=
        (Complex.continuous_ofReal.continuousAt.comp hre).add
          ((Complex.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)
      exact hcomb.congr (Eventually.of_forall fun y ↦ Complex.re_add_im (u y))

end RealAndComplexDefs

section BaireEnvelopes

variable {X : Type*} [MetricSpace X]

/-- Lower `k`-Lipschitz Baire-Inf envelope of a bounded function `u : X → ℝ` on a metric space:
`lowerBaireEnv u k x = ⨅ y, (u y + (k : ℝ) * dist x y)`. -/
private noncomputable def lowerBaireEnv (u : X → ℝ) (k : ℕ) (x : X) : ℝ :=
  ⨅ y : X, (u y + (k : ℝ) * dist x y)

/-- Upper `k`-Lipschitz Baire-Sup envelope of a bounded function `u : X → ℝ` on a metric space:
`upperBaireEnv u k x = ⨆ y, (u y - (k : ℝ) * dist x y)`. -/
private noncomputable def upperBaireEnv (u : X → ℝ) (k : ℕ) (x : X) : ℝ :=
  ⨆ y : X, (u y - (k : ℝ) * dist x y)

private lemma lowerBaireEnv_bddBelow {u : X → ℝ} {C : ℝ} (hC : ∀ y : X, |u y| ≤ C)
    (k : ℕ) (x : X) : BddBelow (range fun y : X ↦ u y + (k : ℝ) * dist x y) := by
  refine ⟨-C, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : -C ≤ u y := (abs_le.mp (hC y)).1
  have h2 : 0 ≤ (k : ℝ) * dist x y := by positivity
  linarith

private lemma upperBaireEnv_bddAbove {u : X → ℝ} {C : ℝ} (hC : ∀ y : X, |u y| ≤ C)
    (k : ℕ) (x : X) : BddAbove (range fun y : X ↦ u y - (k : ℝ) * dist x y) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : u y ≤ C := (abs_le.mp (hC y)).2
  have h2 : 0 ≤ (k : ℝ) * dist x y := by positivity
  linarith

private lemma lowerBaireEnv_le {u : X → ℝ} {C : ℝ} (hC : ∀ y : X, |u y| ≤ C)
    (k : ℕ) (x : X) : lowerBaireEnv u k x ≤ u x := by
  have h := ciInf_le (lowerBaireEnv_bddBelow hC k x) x
  simpa [lowerBaireEnv] using h

private lemma le_upperBaireEnv {u : X → ℝ} {C : ℝ} (hC : ∀ y : X, |u y| ≤ C)
    (k : ℕ) (x : X) : u x ≤ upperBaireEnv u k x := by
  have h := le_ciSup (upperBaireEnv_bddAbove hC k x) x
  simpa [upperBaireEnv] using h

private lemma neg_le_lowerBaireEnv [Nonempty X] {u : X → ℝ} {C : ℝ} (hC : ∀ y : X, |u y| ≤ C)
    (k : ℕ) (x : X) : -C ≤ lowerBaireEnv u k x := by
  refine le_ciInf fun y ↦ ?_
  have h1 : -C ≤ u y := (abs_le.mp (hC y)).1
  have h2 : 0 ≤ (k : ℝ) * dist x y := by positivity
  linarith

private lemma upperBaireEnv_le_const [Nonempty X] {u : X → ℝ} {C : ℝ} (hC : ∀ y : X, |u y| ≤ C)
    (k : ℕ) (x : X) : upperBaireEnv u k x ≤ C := by
  refine ciSup_le fun y ↦ ?_
  have h1 : u y ≤ C := (abs_le.mp (hC y)).2
  have h2 : 0 ≤ (k : ℝ) * dist x y := by positivity
  linarith

private lemma lipschitzWith_lowerBaireEnv [Nonempty X] {u : X → ℝ} {C : ℝ}
    (hC : ∀ y : X, |u y| ≤ C) (k : ℕ) :
    LipschitzWith (k : NNReal) (lowerBaireEnv u k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  rw [Real.dist_eq, abs_le]
  have hstep : ∀ a b : X, lowerBaireEnv u k a - lowerBaireEnv u k b ≤ (k : ℝ) * dist a b := by
    intro a b
    have hle_inf : lowerBaireEnv u k a - (k : ℝ) * dist a b ≤ lowerBaireEnv u k b := by
      refine le_ciInf fun y : X ↦ ?_
      have hle : lowerBaireEnv u k a ≤ u y + (k : ℝ) * dist a y :=
        ciInf_le (lowerBaireEnv_bddBelow hC k a) y
      have htri : dist a y ≤ dist a b + dist b y := dist_triangle a b y
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hmul : (k : ℝ) * dist a y ≤ (k : ℝ) * (dist a b + dist b y) :=
        mul_le_mul_of_nonneg_left htri hk0
      linarith
    linarith
  have h1 := hstep x₁ x₂
  have h2 := hstep x₂ x₁
  rw [dist_comm] at h2
  exact ⟨by simpa using (neg_le_neg h2), by simpa using h1⟩

private lemma lipschitzWith_upperBaireEnv [Nonempty X] {u : X → ℝ} {C : ℝ}
    (hC : ∀ y : X, |u y| ≤ C) (k : ℕ) :
    LipschitzWith (k : NNReal) (upperBaireEnv u k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  rw [Real.dist_eq, abs_le]
  have hstep : ∀ a b : X, upperBaireEnv u k a - upperBaireEnv u k b ≤ (k : ℝ) * dist a b := by
    intro a b
    rw [sub_le_iff_le_add]
    refine ciSup_le (α := ℝ) fun y : X ↦ ?_
    have hle : u y - (k : ℝ) * dist b y ≤ upperBaireEnv u k b :=
      le_ciSup (upperBaireEnv_bddAbove hC k b) y
    have htri : dist b y ≤ dist b a + dist a y := dist_triangle b a y
    rw [dist_comm b a] at htri
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmul : (k : ℝ) * dist b y ≤ (k : ℝ) * (dist a b + dist a y) :=
      mul_le_mul_of_nonneg_left htri hk0
    linarith
  have h1 := hstep x₁ x₂
  have h2 := hstep x₂ x₁
  rw [dist_comm] at h2
  exact ⟨by simpa using (neg_le_neg h2), by simpa using h1⟩

private lemma tendsto_lowerBaireEnv_of_continuousAt [Nonempty X] {u : X → ℝ} {C : ℝ}
    (hC : ∀ y : X, |u y| ≤ C) {x : X} (hx : ContinuousAt u x) :
    Tendsto (fun k : ℕ ↦ lowerBaireEnv u k x) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * C + 1) / δ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hle_u : lowerBaireEnv u k x ≤ u x := lowerBaireEnv_le hC k x
  have hge : u x - ε / 2 ≤ lowerBaireEnv u k x := by
    refine le_ciInf fun y ↦ ?_
    by_cases hdy : dist y x < δ
    · have hu := hball hdy
      rw [Real.dist_eq, abs_lt] at hu
      have hnn : 0 ≤ (k : ℝ) * dist x y := by positivity
      linarith
    · push Not at hdy
      have hdy' : δ ≤ dist x y := by rwa [dist_comm]
      have hkgt : (2 * C + 1) / δ < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
      have hmul : 2 * C + 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hkgt
      have hmul2 : (k : ℝ) * δ ≤ (k : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left hdy' (Nat.cast_nonneg k)
      have hux : u x ≤ C := (abs_le.mp (hC x)).2
      have huy : -C ≤ u y := (abs_le.mp (hC y)).1
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_upperBaireEnv_of_continuousAt [Nonempty X] {u : X → ℝ} {C : ℝ}
    (hC : ∀ y : X, |u y| ≤ C) {x : X} (hx : ContinuousAt u x) :
    Tendsto (fun k : ℕ ↦ upperBaireEnv u k x) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * C + 1) / δ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hge_u : u x ≤ upperBaireEnv u k x := le_upperBaireEnv hC k x
  have hle : upperBaireEnv u k x ≤ u x + ε / 2 := by
    refine ciSup_le fun y ↦ ?_
    by_cases hdy : dist y x < δ
    · have hu := hball hdy
      rw [Real.dist_eq, abs_lt] at hu
      have hnn : 0 ≤ (k : ℝ) * dist x y := by positivity
      linarith
    · push Not at hdy
      have hdy' : δ ≤ dist x y := by rwa [dist_comm]
      have hkgt : (2 * C + 1) / δ < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
      have hmul : 2 * C + 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hkgt
      have hmul2 : (k : ℝ) * δ ≤ (k : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left hdy' (Nat.cast_nonneg k)
      have hux : -C ≤ u x := (abs_le.mp (hC x)).1
      have huy : u y ≤ C := (abs_le.mp (hC y)).2
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end BaireEnvelopes

section ContinuousSandwich

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] in
/-- Every bounded `μ`-almost everywhere continuous real-valued function on a metric space `X` is
`AEStronglyMeasurable` with respect to any Borel measure `μ` (via pointwise `μ`-a.e. convergence of
its continuous lower Baire Lipschitz envelopes). -/
theorem IsCompactRiemannIntegrable.aestronglyMeasurable {μ : Measure X}
    {u : X → ℝ} (hu : IsCompactRiemannIntegrable u μ) :
    AEStronglyMeasurable u μ := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · exact (continuous_of_discreteTopology (f := u)).aestronglyMeasurable
  obtain ⟨⟨C, hC⟩, hae⟩ := hu
  have hC' : ∀ y : X, |u y| ≤ C := fun y ↦ by simpa [Real.norm_eq_abs] using hC y
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k : ℕ ↦ lowerBaireEnv u k)
    (fun k ↦ (lipschitzWith_lowerBaireEnv hC' k).continuous.aestronglyMeasurable) ?_
  filter_upwards [hae] with x hx
  exact tendsto_lowerBaireEnv_of_continuousAt hC' hx

omit [CompactSpace X] in
/-- Every bounded `μ`-almost everywhere continuous real-valued function on a metric space `X` is
`Integrable` with respect to any finite Borel measure `μ`. -/
theorem IsCompactRiemannIntegrable.integrable_of_metric {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} (hu : IsCompactRiemannIntegrable u μ) : Integrable u μ :=
  hu.integrable hu.aestronglyMeasurable

omit [CompactSpace X] in
/-- Every bounded `μ`-almost everywhere continuous complex-valued function on a metric space `X` is
`Integrable` with respect to any finite Borel measure `μ`. -/
theorem IsCompactRiemannIntegrable.integrable_complex {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℂ} (hu : IsCompactRiemannIntegrable u μ) : Integrable u μ := by
  obtain ⟨hre, him⟩ := isCompactRiemannIntegrable_complex_iff.mp hu
  have hu_aesm : AEStronglyMeasurable u μ := by
    have hcomb := (Complex.continuous_ofReal.comp_aestronglyMeasurable hre.aestronglyMeasurable).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable him.aestronglyMeasurable).mul_const
        Complex.I)
    exact hcomb.congr (Eventually.of_forall fun x ↦ Complex.re_add_im (u x))
  exact hu.integrable hu_aesm

omit [CompactSpace X] in
/-- **Continuous sandwich approximation**: for any bounded real-valued function `u : X → ℝ` on a
metric space `X` that is continuous `μ`-almost everywhere with respect to a finite Borel measure
`μ`, and every `ε > 0`, there exist continuous functions `g, h : C(X, ℝ)` satisfying
`g x ≤ u x ≤ h x` for all `x : X` and `∫ x, (h x - g x) ∂μ < ε`. -/
theorem exists_continuous_sandwich_of_ae_continuousAt {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} (hu : IsCompactRiemannIntegrable u μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g h : C(X, ℝ), (∀ x : X, g x ≤ u x ∧ u x ≤ h x) ∧
      ∫ x, (h x - g x) ∂μ < ε := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · refine ⟨⟨fun x ↦ hEmpty.elim x, continuous_of_discreteTopology⟩,
      ⟨fun x ↦ hEmpty.elim x, continuous_of_discreteTopology⟩,
      fun x ↦ hEmpty.elim x, ?_⟩
    simpa [integral_of_isEmpty] using hε
  obtain ⟨⟨C, hC⟩, hae⟩ := hu
  have hC' : ∀ y : X, |u y| ≤ C := fun y ↦ by simpa [Real.norm_eq_abs] using hC y
  let gSeq : ℕ → C(X, ℝ) := fun k ↦
    ⟨lowerBaireEnv u k, (lipschitzWith_lowerBaireEnv hC' k).continuous⟩
  let hSeq : ℕ → C(X, ℝ) := fun k ↦
    ⟨upperBaireEnv u k, (lipschitzWith_upperBaireEnv hC' k).continuous⟩
  have hsand : ∀ k x, gSeq k x ≤ u x ∧ u x ≤ hSeq k x := fun k x ↦
    ⟨lowerBaireEnv_le hC' k x, le_upperBaireEnv hC' k x⟩
  have hdiff_bound : ∀ k, ∀ᵐ x ∂μ, ‖hSeq k x - gSeq k x‖ ≤ 2 * C := fun k ↦
    Eventually.of_forall fun x ↦ by
      have h1 : -C ≤ gSeq k x := neg_le_lowerBaireEnv hC' k x
      have h2 : hSeq k x ≤ C := upperBaireEnv_le_const hC' k x
      have h3 : gSeq k x ≤ hSeq k x := (hsand k x).1.trans (hsand k x).2
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h3)]
      linarith
  have hdiff_tendsto : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ hSeq k x - gSeq k x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have h1 : Tendsto (fun k : ℕ ↦ hSeq k x) atTop (𝓝 (u x)) :=
      tendsto_upperBaireEnv_of_continuousAt hC' hx
    have h2 : Tendsto (fun k : ℕ ↦ gSeq k x) atTop (𝓝 (u x)) :=
      tendsto_lowerBaireEnv_of_continuousAt hC' hx
    simpa only [sub_self] using h1.sub h2
  have hlim : Tendsto (fun k : ℕ ↦ ∫ x, (hSeq k x - gSeq k x) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : X ↦ 2 * C)
      (fun k ↦ ((hSeq k).continuous.sub (gSeq k).continuous).aestronglyMeasurable)
      (integrable_const (2 * C)) hdiff_bound hdiff_tendsto
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
  have hK0 := hK K le_rfl
  rw [Real.dist_eq, sub_zero] at hK0
  exact ⟨gSeq K, hSeq K, hsand K, lt_of_le_of_lt (le_abs_self _) hK0⟩

/-- **Abstract sandwich propagation for real-valued averaging functionals**: let
`L : ι → (X → ℝ) → ℝ` be a family of functionals indexed along a filter `l` such that
`L i f → ∫ x, f x ∂μ` for every `f : C(X, ℝ)`. Then `L i u → ∫ x, u x ∂μ` for every
`IsCompactRiemannIntegrable u μ` satisfying the upper and lower sandwich monotonicity inequalities
against continuous functions. -/
theorem tendsto_of_forall_continuousMap_tendsto {ι : Type*} {l : Filter ι}
    {μ : Measure X} [IsFiniteMeasure μ]
    {L : ι → (X → ℝ) → ℝ}
    (hcont : ∀ f : C(X, ℝ), Tendsto (fun i ↦ L i f) l (𝓝 (∫ x, f x ∂μ)))
    {u : X → ℝ} (hu : IsCompactRiemannIntegrable u μ)
    (hmono_lo : ∀ g : C(X, ℝ), (∀ x, g x ≤ u x) → ∀ᶠ i in l, L i g ≤ L i u)
    (hmono_hi : ∀ h : C(X, ℝ), (∀ x, u x ≤ h x) → ∀ᶠ i in l, L i u ≤ L i h) :
    Tendsto (fun i ↦ L i u) l (𝓝 (∫ x, u x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, h, hsand, hint_diff⟩ :=
    exists_continuous_sandwich_of_ae_continuousAt hu (ε := ε / 2) (half_pos hε)
  have hg_int : Integrable g μ := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh_int : Integrable h μ := h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu_int : Integrable u μ := hu.integrable_of_metric
  have hgu : ∫ x, g x ∂μ ≤ ∫ x, u x ∂μ := integral_mono hg_int hu_int fun x ↦ (hsand x).1
  have huh : ∫ x, u x ∂μ ≤ ∫ x, h x ∂μ := integral_mono hu_int hh_int fun x ↦ (hsand x).2
  have hdiff_eq : (∫ x, h x ∂μ) - ∫ x, g x ∂μ = ∫ x, (h x - g x) ∂μ :=
    (integral_sub hh_int hg_int).symm
  have hL_g : ∀ᶠ i in l, dist (L i g) (∫ x, g x ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont g) (ε / 2) (half_pos hε)
  have hL_h : ∀ᶠ i in l, dist (L i h) (∫ x, h x ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont h) (ε / 2) (half_pos hε)
  filter_upwards [hmono_lo g (fun x ↦ (hsand x).1), hmono_hi h (fun x ↦ (hsand x).2),
    hL_g, hL_h] with i hlo hhi hdg hdh
  rw [Real.dist_eq, abs_lt] at hdg hdh ⊢
  constructor <;> linarith

end ContinuousSandwich

end MeasureTheory
