module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous Sandwiches and Riemann Integrability on Compact Hausdorff Spaces

This module develops continuous-function sandwich approximations and Riemann integrability with
respect to Borel measures on compact Hausdorff spaces, together with transfer theorems that upgrade
ergodic/equidistribution averages along continuous trajectories from continuous test functions to
bounded almost-everywhere continuous observables.

## Main declarations

- `MeasureTheory.exists_continuous_sandwich_indicator`: approximates the indicator function of any
  set with `μ`-null frontier between two `[0, 1]`-valued continuous functions with arbitrarily small
  `L¹` gap, for a regular Borel measure `μ` on a compact Hausdorff space.
- `MeasureTheory.exists_continuous_sandwich_indicator_of_isOpen`: specialized indicator sandwich
  for an open set with `μ`-null frontier.
- `MeasureTheory.IsRiemannIntegrable`: boundedness of range together with `μ`-almost everywhere
  continuity, equipped with `isRiemannIntegrable_def`, `isRiemannIntegrable_iff`, algebraic closure
  lemmas (`of_continuous`, `const`, `add`, `sub`, `neg`, `smul`, `sum`, `re`, `im`,
  `isRiemannIntegrable_complex_iff`), indicator integrability
  (`isRiemannIntegrable_indicator_const_of_measure_frontier_eq_zero`), Bochner integrability
  (`IsRiemannIntegrable.integrable`), and homeomorphism invariance
  (`isRiemannIntegrable_comp_homeomorph`).
- `MeasureTheory.isRiemannIntegrable_real_iff_continuous_sandwich`: characterizes real-valued
  Riemann integrability on a compact Hausdorff space with a finite outer regular Borel measure via
  arbitrarily tight continuous upper and lower envelopes.
- `MeasureTheory.tendsto_oneSided_of_isRiemannIntegrable_real`,
  `MeasureTheory.tendsto_oneSided_of_isRiemannIntegrable_complex`,
  `MeasureTheory.tendsto_twoSided_of_isRiemannIntegrable_real`,
  `MeasureTheory.tendsto_twoSided_of_isRiemannIntegrable_complex`,
  `MeasureTheory.tendsto_oneSided_lintegral_of_isRiemannIntegrable_nonneg`,
  `MeasureTheory.tendsto_twoSided_lintegral_of_isRiemannIntegrable_nonneg`,
  `MeasureTheory.tendsto_oneSided_lintegral_of_isRiemannIntegrable_real`,
  `MeasureTheory.tendsto_twoSided_lintegral_of_isRiemannIntegrable_real`: transfer one-sided and
  two-sided continuous-time equidistribution limits from continuous functions to Riemann integrable
  observables (including unconditional lower/shifted Lebesgue-integral versions requiring no
  trajectory measurability hypothesis).
-/

public section

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

section IndicatorSandwich

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private lemma exists_continuous_sandwich_indicator_aux (μ : Measure X) [μ.Regular]
    {A B S : Set X} (hA : IsOpen A) (hB : IsClosed B) (hAS : A ⊆ S) (hSB : S ⊆ B)
    (hBA : μ (B \ A) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : C(X, ℝ),
      (∀ x, u₁ x ∈ Set.Icc (0 : ℝ) 1 ∧ u₂ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, u₁ x ≤ S.indicator 1 x ∧ S.indicator 1 x ≤ u₂ x) ∧
      ∫ x, (u₂ x - u₁ x) ∂μ < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using not_le_of_gt hε2
  obtain ⟨K₁, hK₁A, hK₁c, hμK₁⟩ :=
    hA.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top μ A) hδ
  obtain ⟨U', hBU', hU'o, -, hμU'⟩ :=
    hB.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top μ B) hδ
  obtain ⟨u₁, hu₁0, hu₁1, hu₁Icc⟩ := exists_continuous_zero_one_of_isClosed
    hA.isClosed_compl hK₁c.isClosed (Set.disjoint_compl_left_iff_subset.mpr hK₁A)
  obtain ⟨u₂, hu₂0, hu₂1, hu₂Icc⟩ := exists_continuous_zero_one_of_isClosed
    hU'o.isClosed_compl hB (Set.disjoint_compl_left_iff_subset.mpr hBU')
  refine ⟨u₁, u₂, fun x ↦ ⟨hu₁Icc x, hu₂Icc x⟩, fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Pi.one_apply]
      exact (hu₁Icc x).2
    · simp only [Set.indicator_of_notMem hx]
      have hxA : x ∈ Aᶜ := fun h ↦ hx (hAS h)
      exact (hu₁0 hxA).le
  · by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Pi.one_apply]
      exact (hu₂1 (hSB hx)).symm.le
    · simp only [Set.indicator_of_notMem hx]
      exact (hu₂Icc x).1
  · have hsub : U' \ K₁ ⊆ (U' \ B) ∪ (B \ A) ∪ (A \ K₁) := by
      intro x ⟨hxU', hxK₁⟩
      by_cases hxB : x ∈ B
      · by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxA, hxK₁⟩
        · exact Or.inl (Or.inr ⟨hxB, hxA⟩)
      · exact Or.inl (Or.inl ⟨hxU', hxB⟩)
    have hle : ∀ x, u₂ x - u₁ x ≤ (U' \ K₁).indicator (1 : X → ℝ) x := by
      intro x
      by_cases hx : x ∈ U' \ K₁
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        linarith [(hu₁Icc x).1, (hu₂Icc x).2]
      · simp only [Set.indicator_of_notMem hx]
        by_cases hxU' : x ∈ U'
        · have hxK₁ : x ∈ K₁ := by
            by_contra h
            exact hx ⟨hxU', h⟩
          have h1 : u₁ x = 1 := hu₁1 hxK₁
          linarith [(hu₂Icc x).2]
        · have h2 : u₂ x = 0 := hu₂0 hxU'
          linarith [(hu₁Icc x).1]
    have hint1 : Integrable (fun x ↦ u₂ x - u₁ x) μ :=
      (u₂.continuous.sub u₁.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable ((U' \ K₁).indicator (1 : X → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hU'o.measurableSet.diff hK₁c.measurableSet)
    have hint_le : ∫ x, (u₂ x - u₁ x) ∂μ ≤ μ.real (U' \ K₁) := by
      calc ∫ x, (u₂ x - u₁ x) ∂μ
          ≤ ∫ x, (U' \ K₁).indicator (1 : X → ℝ) x ∂μ := integral_mono hint1 hint2 hle
        _ = μ.real (U' \ K₁) := by
            simp [integral_indicator (hU'o.measurableSet.diff hK₁c.measurableSet)]
    have hμ_lt : μ (U' \ K₁) < ENNReal.ofReal ε := by
      calc μ (U' \ K₁)
          ≤ μ ((U' \ B) ∪ (B \ A) ∪ (A \ K₁)) := measure_mono hsub
        _ ≤ μ ((U' \ B) ∪ (B \ A)) + μ (A \ K₁) := measure_union_le _ _
        _ ≤ μ (U' \ B) + μ (B \ A) + μ (A \ K₁) := by
            gcongr
            exact measure_union_le _ _
        _ = μ (U' \ B) + μ (A \ K₁) := by rw [hBA, add_zero]
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hμU' hμK₁
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
    exact hint_le.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hμ_lt)

/-- For a regular Borel measure `μ` on a compact Hausdorff space `X` and any set `S ⊆ X` whose
frontier has `μ`-measure zero, the indicator function of `S` can be sandwiched between two
`[0, 1]`-valued continuous functions whose difference has `μ`-integral smaller than any given
`ε > 0`. -/
theorem exists_continuous_sandwich_indicator (μ : Measure X) [μ.Regular]
    (S : Set X) (hS : μ (frontier S) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : C(X, ℝ),
      (∀ x, u₁ x ∈ Set.Icc (0 : ℝ) 1 ∧ u₂ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, u₁ x ≤ S.indicator 1 x ∧ S.indicator 1 x ≤ u₂ x) ∧
      ∫ x, (u₂ x - u₁ x) ∂μ < ε :=
  exists_continuous_sandwich_indicator_aux μ isOpen_interior isClosed_closure
    interior_subset subset_closure hS hε

/-- For a regular Borel measure `μ` on a compact Hausdorff space `X` and an open set `U ⊆ X` whose
frontier has `μ`-measure zero, the indicator function of `U` can be sandwiched between two
`[0, 1]`-valued continuous functions whose difference has `μ`-integral smaller than any given
`ε > 0`. -/
theorem exists_continuous_sandwich_indicator_of_isOpen (μ : Measure X) [μ.Regular]
    (U : Set X) (hU : IsOpen U) (hU_fr : μ (frontier U) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : C(X, ℝ),
      (∀ x, u₁ x ∈ Set.Icc (0 : ℝ) 1 ∧ u₂ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, u₁ x ≤ U.indicator 1 x ∧ U.indicator 1 x ≤ u₂ x) ∧
      ∫ x, (u₂ x - u₁ x) ∂μ < ε :=
  exists_continuous_sandwich_indicator_aux μ hU isClosed_closure
    Set.Subset.rfl subset_closure (by simpa only [frontier, hU.interior_eq] using hU_fr) hε

end IndicatorSandwich

section IsRiemannIntegrable

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]

/-- A function `u : X → E` is Riemann integrable with respect to `μ` if its range is bounded and
`u` is continuous `μ`-almost everywhere. -/
def IsRiemannIntegrable (μ : Measure X) (u : X → E) : Prop :=
  Bornology.IsBounded (Set.range u) ∧ ∀ᵐ x ∂μ, ContinuousAt u x

/-- Definitional characterization of `MeasureTheory.IsRiemannIntegrable`. -/
theorem isRiemannIntegrable_def {μ : Measure X} {u : X → E} :
    IsRiemannIntegrable μ u ↔
      Bornology.IsBounded (Set.range u) ∧ ∀ᵐ x ∂μ, ContinuousAt u x :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsRiemannIntegrable` in terms of boundedness and
almost-everywhere continuity. -/
@[simp, grind =]
theorem isRiemannIntegrable_iff {μ : Measure X} {u : X → E} :
    IsRiemannIntegrable μ u ↔
      Bornology.IsBounded (Set.range u) ∧ ∀ᵐ x ∂μ, ContinuousAt u x :=
  Iff.rfl

/-- A Riemann integrable function has bounded range. -/
theorem IsRiemannIntegrable.isBounded {μ : Measure X} {u : X → E}
    (hu : IsRiemannIntegrable μ u) : Bornology.IsBounded (Set.range u) :=
  hu.1

/-- A Riemann integrable function is continuous almost everywhere. -/
theorem IsRiemannIntegrable.ae_continuousAt {μ : Measure X} {u : X → E}
    (hu : IsRiemannIntegrable μ u) : ∀ᵐ x ∂μ, ContinuousAt u x :=
  hu.2

/-- Every continuous function on a compact space is Riemann integrable. -/
theorem IsRiemannIntegrable.of_continuous [CompactSpace X] {μ : Measure X} {u : X → E}
    (hu : Continuous u) : IsRiemannIntegrable μ u :=
  ⟨(isCompact_range hu).isBounded, Eventually.of_forall fun _ ↦ hu.continuousAt⟩

/-- Every constant function is Riemann integrable. -/
theorem isRiemannIntegrable_const (μ : Measure X) (c : E) :
    IsRiemannIntegrable μ (fun _ : X ↦ c) := by
  refine ⟨(Bornology.isBounded_singleton (x := c)).subset ?_,
    Eventually.of_forall fun _ ↦ continuousAt_const⟩
  rintro _ ⟨_, rfl⟩
  exact Set.mem_singleton c

/-- The sum of two Riemann integrable functions is Riemann integrable. -/
theorem IsRiemannIntegrable.add {μ : Measure X} {u v : X → E}
    (hu : IsRiemannIntegrable μ u) (hv : IsRiemannIntegrable μ v) :
    IsRiemannIntegrable μ (fun x ↦ u x + v x) := by
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp hv.isBounded
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨C₁ + C₂, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hC₁ _ ⟨x, rfl⟩) (hC₂ _ ⟨x, rfl⟩))
  · filter_upwards [hu.ae_continuousAt, hv.ae_continuousAt] with x hux hvx
    exact hux.add hvx

/-- The negation of a Riemann integrable function is Riemann integrable. -/
theorem IsRiemannIntegrable.neg {μ : Measure X} {u : X → E}
    (hu : IsRiemannIntegrable μ u) : IsRiemannIntegrable μ (fun x ↦ -u x) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    simpa [norm_neg] using hC _ ⟨x, rfl⟩
  · filter_upwards [hu.ae_continuousAt] with x hux
    exact hux.neg

/-- The difference of two Riemann integrable functions is Riemann integrable. -/
theorem IsRiemannIntegrable.sub {μ : Measure X} {u v : X → E}
    (hu : IsRiemannIntegrable μ u) (hv : IsRiemannIntegrable μ v) :
    IsRiemannIntegrable μ (fun x ↦ u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Scalar multiples of a Riemann integrable function are Riemann integrable. -/
theorem IsRiemannIntegrable.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {μ : Measure X} {u : X → E} (c : 𝕜) (hu : IsRiemannIntegrable μ u) :
    IsRiemannIntegrable μ (fun x ↦ c • u x) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * max C 0, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hC _ ⟨x, rfl⟩).trans (le_max_left C 0)) (norm_nonneg c)
  · filter_upwards [hu.ae_continuousAt] with x hux
    exact hux.const_smul c

/-- Finite sums of Riemann integrable functions are Riemann integrable. -/
theorem IsRiemannIntegrable.sum {ι : Type*} (s : Finset ι) {μ : Measure X} {f : ι → X → E}
    (hf : ∀ i ∈ s, IsRiemannIntegrable μ (f i)) :
    IsRiemannIntegrable μ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isRiemannIntegrable_const μ (0 : E)
  | insert a t hat ih =>
    have ha : IsRiemannIntegrable μ (f a) := hf a (Finset.mem_insert_self a t)
    have ht : IsRiemannIntegrable μ (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hat] using ha.add ht

/-- The real part of a complex-valued Riemann integrable function is Riemann integrable. -/
theorem IsRiemannIntegrable.re {μ : Measure X} {u : X → ℂ} (hu : IsRiemannIntegrable μ u) :
    IsRiemannIntegrable μ (fun x ↦ (u x).re) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (Complex.abs_re_le_norm (u x)).trans (hC _ ⟨x, rfl⟩)
  · filter_upwards [hu.ae_continuousAt] with x hux
    exact Complex.continuous_re.continuousAt.comp hux

/-- The imaginary part of a complex-valued Riemann integrable function is Riemann integrable. -/
theorem IsRiemannIntegrable.im {μ : Measure X} {u : X → ℂ} (hu : IsRiemannIntegrable μ u) :
    IsRiemannIntegrable μ (fun x ↦ (u x).im) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (Complex.abs_im_le_norm (u x)).trans (hC _ ⟨x, rfl⟩)
  · filter_upwards [hu.ae_continuousAt] with x hux
    exact Complex.continuous_im.continuousAt.comp hux

/-- A complex-valued function is Riemann integrable if and only if both its real and imaginary parts
are Riemann integrable. -/
theorem isRiemannIntegrable_complex_iff {μ : Measure X} {u : X → ℂ} :
    IsRiemannIntegrable μ u ↔
      IsRiemannIntegrable μ (fun x ↦ (u x).re) ∧ IsRiemannIntegrable μ (fun x ↦ (u x).im) := by
  refine ⟨fun hu ↦ ⟨hu.re, hu.im⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  have hofReal : ∀ {v : X → ℝ}, IsRiemannIntegrable μ v →
      IsRiemannIntegrable μ (fun x ↦ (v x : ℂ)) := by
    intro v hv
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hv.isBounded
    refine ⟨isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      simpa using hC _ ⟨x, rfl⟩
    · filter_upwards [hv.ae_continuousAt] with x hvx
      exact Complex.continuous_ofReal.continuousAt.comp hvx
  have hsum : IsRiemannIntegrable μ
      (fun x ↦ ((u x).re : ℂ) + Complex.I • ((u x).im : ℂ)) :=
    (hofReal hre).add ((hofReal him).smul Complex.I)
  have heq : (fun x ↦ ((u x).re : ℂ) + Complex.I • ((u x).im : ℂ)) = u := by
    funext x
    rw [smul_eq_mul, mul_comm, Complex.re_add_im]
  rwa [heq] at hsum

/-- The constant-valued indicator function of any set whose frontier has measure zero is Riemann
integrable. -/
theorem isRiemannIntegrable_indicator_const_of_measure_frontier_eq_zero {μ : Measure X}
    {S : Set X} (hS : μ (frontier S) = 0) (c : E) :
    IsRiemannIntegrable μ (S.indicator fun _ ↦ c) := by
  refine ⟨((Set.finite_singleton c).insert 0).isBounded.subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · have hae : ∀ᵐ x ∂μ, x ∉ frontier S := ae_iff.mpr (by simpa using hS)
    filter_upwards [hae] with x hx
    by_cases hxint : x ∈ interior S
    · have heq : (S.indicator fun _ ↦ c) =ᶠ[𝓝 x] (fun _ ↦ c) := by
        filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
        exact Set.indicator_of_mem (interior_subset hy) _
      exact continuousAt_const.congr heq.symm
    · have hxcl : x ∉ closure S := fun h ↦ hx ⟨h, hxint⟩
      have heq : (S.indicator fun _ ↦ c) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
        exact Set.indicator_of_notMem (fun hyS ↦ hy (subset_closure hyS)) _
      exact continuousAt_const.congr heq.symm

/-- Every Riemann integrable function into a second-countable normed group is Bochner integrable
with respect to a finite Borel measure. -/
theorem IsRiemannIntegrable.integrable [BorelSpace X] [SecondCountableTopology E]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → E} (hu : IsRiemannIntegrable μ u) :
    Integrable u μ := by
  let C : Set X := {x | ContinuousAt u x}
  have hCm : MeasurableSet C := measurableSet_of_continuousAt u
  have hCcont : ContinuousOn u C := continuousOn_of_forall_continuousAt fun _ hx ↦ hx
  have hmeas : AEStronglyMeasurable u μ := by
    have hrest : μ.restrict C = μ := Measure.restrict_eq_self_of_ae_mem hu.ae_continuousAt
    rw [← hrest]
    exact hCcont.aestronglyMeasurable hCm
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded
  exact Integrable.of_bound hmeas M (Eventually.of_forall fun x ↦ hM _ ⟨x, rfl⟩)

/-- Riemann integrability is invariant under measure-preserving homeomorphisms. -/
theorem isRiemannIntegrable_comp_homeomorph {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y) (he : MeasurePreserving e μ ν) {u : Y → E} :
    IsRiemannIntegrable ν u ↔ IsRiemannIntegrable μ (u ∘ e) := by
  have hrange : Set.range (u ∘ e) = Set.range u := e.surjective.range_comp u
  have hcont_iff : ∀ x : X, ContinuousAt (u ∘ e) x ↔ ContinuousAt u (e x) := by
    intro x
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.continuous.continuousAt⟩
    have hcomp : ContinuousAt ((u ∘ e) ∘ e.symm) (e x) := by
      have hx : ContinuousAt (u ∘ e) (e.symm (e x)) := by simpa using h
      exact hx.comp e.symm.continuous.continuousAt
    have heq : (u ∘ e) ∘ e.symm = u := by
      funext y
      simp
    rwa [heq] at hcomp
  have hae : (∀ᵐ y ∂ν, ContinuousAt u y) ↔ (∀ᵐ x ∂μ, ContinuousAt (u ∘ e) x) := by
    rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable (measurableSet_of_continuousAt u)]
    exact eventually_congr (Eventually.of_forall fun x ↦ (hcont_iff x).symm)
  simp only [isRiemannIntegrable_iff, hrange, hae]

end IsRiemannIntegrable

section ContinuousSandwichCharacterization

private lemma exists_local_continuous_sandwich {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {v : X → ℝ} {M δ : ℝ} (hM : ∀ y, |v y| ≤ M)
    (hδ : 0 < δ) {x : X} (hx : ContinuousAt v x) :
    ∃ U : Set X, ∃ a b : C(X, ℝ),
      IsOpen U ∧ x ∈ U ∧
      (∀ y, -M ≤ a y ∧ a y ≤ v y ∧ v y ≤ b y ∧ b y ≤ M) ∧
      (∀ y ∈ U, b y - a y ≤ 2 * δ) := by
  have hW_nhds : v ⁻¹' Metric.ball (v x) δ ∈ 𝓝 x :=
    hx.preimage_mem_nhds (Metric.ball_mem_nhds (v x) hδ)
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp hW_nhds
  obtain ⟨U, hUo, hxU, hUcl⟩ := normal_exists_closure_subset
    isClosed_singleton hWo (Set.singleton_subset_iff.mpr hxW)
  obtain ⟨φ, hφ0, hφ1, hφIcc⟩ := exists_continuous_zero_one_of_isClosed
    hWo.isClosed_compl isClosed_closure (Set.disjoint_compl_left_iff_subset.mpr hUcl)
  let lo : ℝ := max (-M) (v x - δ)
  let hi : ℝ := min M (v x + δ)
  let a : C(X, ℝ) :=
    ContinuousMap.const X lo * φ + ContinuousMap.const X (-M) * (1 - φ)
  let b : C(X, ℝ) :=
    ContinuousMap.const X hi * φ + ContinuousMap.const X M * (1 - φ)
  refine ⟨U, a, b, hUo, Set.singleton_subset_iff.mp hxU, fun y ↦ ?_, fun y hyU ↦ ?_⟩
  · have hφ_lo : 0 ≤ φ y := (hφIcc y).1
    have hφ_hi : φ y ≤ 1 := (hφIcc y).2
    have hvy : -M ≤ v y ∧ v y ≤ M := abs_le.mp (hM y)
    have hloM : -M ≤ lo := le_max_left _ _
    have hhiM : hi ≤ M := min_le_left _ _
    have ha_ge : -M ≤ a y := by
      change -M ≤ lo * φ y + (-M) * (1 - φ y)
      nlinarith
    have hb_le : b y ≤ M := by
      change hi * φ y + M * (1 - φ y) ≤ M
      nlinarith
    by_cases hyW : y ∈ W
    · have hdist : |v y - v x| < δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hWsub hyW
      have hv_lo : lo ≤ v y := max_le hvy.1 (by linarith [(abs_lt.mp hdist).1])
      have hv_hi : v y ≤ hi := le_min hvy.2 (by linarith [(abs_lt.mp hdist).2])
      refine ⟨ha_ge, ?_, ?_, hb_le⟩
      · change lo * φ y + (-M) * (1 - φ y) ≤ v y
        nlinarith
      · change v y ≤ hi * φ y + M * (1 - φ y)
        nlinarith
    · have hφy : φ y = 0 := hφ0 hyW
      refine ⟨ha_ge, ?_, ?_, hb_le⟩
      · change lo * φ y + (-M) * (1 - φ y) ≤ v y
        rw [hφy]
        linarith
      · change v y ≤ hi * φ y + M * (1 - φ y)
        rw [hφy]
        linarith
  · have hφy : φ y = 1 := hφ1 (subset_closure hyU)
    have ha_eq : a y = lo := by
      change lo * φ y + (-M) * (1 - φ y) = lo
      rw [hφy]
      ring
    have hb_eq : b y = hi := by
      change hi * φ y + M * (1 - φ y) = hi
      rw [hφy]
      ring
    rw [ha_eq, hb_eq]
    have hlo : v x - δ ≤ lo := le_max_right _ _
    have hhi : hi ≤ v x + δ := min_le_right _ _
    linarith

private lemma exists_finite_continuous_sandwich {X ι : Type*} [TopologicalSpace X]
    {v : X → ℝ} {M δ : ℝ} (hM : ∀ y, |v y| ≤ M) (U : ι → Set X) (a b : ι → C(X, ℝ))
    (hab : ∀ i y, -M ≤ a i y ∧ a i y ≤ v y ∧ v y ≤ b i y ∧ b i y ≤ M)
    (hgap : ∀ i, ∀ y ∈ U i, b i y - a i y ≤ 2 * δ) (s : Finset ι) :
    ∃ u₁ u₂ : C(X, ℝ),
      (∀ y, -M ≤ u₁ y ∧ u₁ y ≤ v y ∧ v y ≤ u₂ y ∧ u₂ y ≤ M) ∧
      (∀ y ∈ ⋃ i ∈ s, U i, u₂ y - u₁ y ≤ 2 * δ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ContinuousMap.const X (-M), ContinuousMap.const X M, fun y ↦ ?_, by simp⟩
    have hvy := abs_le.mp (hM y)
    exact ⟨le_rfl, hvy.1, hvy.2, le_rfl⟩
  | insert i t _ ih =>
    obtain ⟨u₁, u₂, hu_bnd, hu_gap⟩ := ih
    refine ⟨u₁ ⊔ a i, u₂ ⊓ b i, fun y ↦ ?_, fun y hy ↦ ?_⟩
    · have h1 := hu_bnd y
      have h2 := hab i y
      exact ⟨le_max_of_le_left h1.1, max_le h1.2.1 h2.2.1,
        le_min h1.2.2.1 h2.2.2.1, min_le_of_left_le h1.2.2.2⟩
    · simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hy
      rcases hy with ⟨j, rfl | hjt, hyj⟩
      · have hle1 : a j y ≤ (u₁ ⊔ a j) y := le_max_right _ _
        have hle2 : (u₂ ⊓ b j) y ≤ b j y := min_le_right _ _
        linarith [hgap j y hyj]
      · have hle1 : u₁ y ≤ (u₁ ⊔ a i) y := le_max_left _ _
        have hle2 : (u₂ ⊓ b i) y ≤ u₂ y := min_le_left _ _
        have hy_t : y ∈ ⋃ k ∈ t, U k := Set.mem_iUnion₂.mpr ⟨j, hjt, hyj⟩
        linarith [hu_gap y hy_t]

private lemma isRiemannIntegrable_real_of_continuous_sandwich {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {v : X → ℝ}
    (h : ∀ ε > 0, ∃ u₁ u₂ : C(X, ℝ),
      (∀ x, u₁ x ≤ v x ∧ v x ≤ u₂ x) ∧ ∫ x, (u₂ x - u₁ x) ∂μ < ε) :
    IsRiemannIntegrable μ v := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u₁, u₂, huv, -⟩ := h 1 zero_lt_one
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_range u₁.continuous).isBounded
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_range u₂.continuous).isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨max C₁ C₂, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Real.norm_eq_abs, abs_le]
    have h1 : -C₁ ≤ u₁ x := (abs_le.mp (by simpa [Real.norm_eq_abs] using hC₁ _ ⟨x, rfl⟩)).1
    have h2 : u₂ x ≤ C₂ := (abs_le.mp (by simpa [Real.norm_eq_abs] using hC₂ _ ⟨x, rfl⟩)).2
    exact ⟨by linarith [(huv x).1, le_max_left C₁ C₂],
      by linarith [(huv x).2, le_max_right C₁ C₂]⟩
  · have hseq : ∀ n : ℕ, ∃ u₁ u₂ : C(X, ℝ),
        (∀ x, u₁ x ≤ v x ∧ v x ≤ u₂ x) ∧ ∫ x, (u₂ x - u₁ x) ∂μ < 1 / ((n : ℝ) + 1) :=
      fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    choose u₁ u₂ huv hint using hseq
    let A : ℕ → Set X := fun k ↦ {x | ∀ n, (1 : ℝ) / ((k : ℝ) + 1) ≤ u₂ n x - u₁ n x}
    have hA_null : ∀ k : ℕ, μ (A k) = 0 := by
      intro k
      have hle_all : ∀ n : ℕ, μ.real (A k) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
        intro n
        let B : Set X := {x | (1 : ℝ) / ((k : ℝ) + 1) ≤ u₂ n x - u₁ n x}
        have hAB : A k ⊆ B := fun x hx ↦ hx n
        have hnonneg : ∀ᵐ x ∂μ, 0 ≤ u₂ n x - u₁ n x :=
          Eventually.of_forall fun x ↦ by linarith [(huv n x).1, (huv n x).2]
        have hint_n : Integrable (fun x ↦ u₂ n x - u₁ n x) μ :=
          ((u₂ n).continuous.sub (u₁ n).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint_n
          ((1 : ℝ) / ((k : ℝ) + 1))
        have hmul : (1 : ℝ) / ((k : ℝ) + 1) * μ.real (A k) < 1 / ((n : ℝ) + 1) := by
          calc (1 : ℝ) / ((k : ℝ) + 1) * μ.real (A k)
              ≤ (1 : ℝ) / ((k : ℝ) + 1) * μ.real B :=
                mul_le_mul_of_nonneg_left (measureReal_mono hAB) (by positivity)
            _ ≤ ∫ x, (u₂ n x - u₁ n x) ∂μ := hmarkov
            _ < 1 / ((n : ℝ) + 1) := hint n
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hmul' := mul_lt_mul_of_pos_left hmul hkpos
        have hlhs : ((k : ℝ) + 1) * ((1 : ℝ) / ((k : ℝ) + 1) * μ.real (A k)) =
            μ.real (A k) := by
          field_simp [hkpos.ne']
        have hrhs : ((k : ℝ) + 1) * ((1 : ℝ) / ((n : ℝ) + 1)) =
            ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
          ring
        linarith
      have hlim : Tendsto (fun n : ℕ ↦ ((k : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have hcomp := (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 1)).comp
          (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        simp
      have hle0 : μ.real (A k) ≤ 0 := ge_of_tendsto' hlim hle_all
      have heq0 : μ.real (A k) = 0 := le_antisymm hle0 measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top μ (A k))).mp heq0
    have hU_null : μ (⋃ k : ℕ, A k) = 0 := measure_iUnion_null hA_null
    have hae : ∀ᵐ x ∂μ, x ∉ ⋃ k : ℕ, A k := compl_mem_ae_iff.mpr hU_null
    filter_upwards [hae] with x hx
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have hxAk : x ∉ A k := fun h ↦ hx (Set.mem_iUnion.mpr ⟨k, h⟩)
    have hex : ∃ n, u₂ n x - u₁ n x < 1 / ((k : ℝ) + 1) := by
      simpa [A] using hxAk
    obtain ⟨n, hn⟩ := hex
    have h1 : ∀ᶠ y in 𝓝 x, dist (u₁ n y) (u₁ n x) < ε / 2 :=
      Metric.tendsto_nhds.mp (u₁ n).continuous.continuousAt (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ y in 𝓝 x, dist (u₂ n y) (u₂ n x) < ε / 2 :=
      Metric.tendsto_nhds.mp (u₂ n).continuous.continuousAt (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [Real.dist_eq, abs_lt] at hy1 hy2 ⊢
    have hvx := huv n x
    have hvy := huv n y
    constructor <;> linarith

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private lemma isRiemannIntegrable_real_imp_continuous_sandwich (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {v : X → ℝ} (hv : IsRiemannIntegrable μ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : C(X, ℝ),
      (∀ x, u₁ x ≤ v x ∧ v x ≤ u₂ x) ∧ ∫ x, (u₂ x - u₁ x) ∂μ < ε := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hv.isBounded
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM : ∀ y, |v y| ≤ M := by
    intro y
    have h1 : |v y| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ _ ⟨y, rfl⟩
    linarith [le_max_left M₀ 0]
  let δ : ℝ := ε / (4 * (μ.real Set.univ + 1))
  have hδ_pos : 0 < δ := by
    have : 0 < μ.real Set.univ + 1 := by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
    positivity
  let η : ℝ := ε / (4 * M)
  have hη_pos : 0 < η := by positivity
  let D : Set X := {x | ¬ ContinuousAt v x}
  have hμD : μ D = 0 := ae_iff.mp hv.ae_continuousAt
  have hμD_lt : μ D < ENNReal.ofReal η := by
    rw [hμD]
    exact ENNReal.ofReal_pos.mpr hη_pos
  obtain ⟨V, hDV, hVo, hμV⟩ := Set.exists_isOpen_lt_of_lt D (ENNReal.ofReal η) hμD_lt
  let K : Set X := Vᶜ
  have hKc : IsCompact K := hVo.isClosed_compl.isCompact
  have hKcont : ∀ x : K, ContinuousAt v x.1 := by
    intro x
    by_contra h
    exact x.2 (hDV h)
  have hloc : ∀ x : K, ∃ U : Set X, ∃ a b : C(X, ℝ),
      IsOpen U ∧ x.1 ∈ U ∧
      (∀ y, -M ≤ a y ∧ a y ≤ v y ∧ v y ≤ b y ∧ b y ≤ M) ∧
      (∀ y ∈ U, b y - a y ≤ 2 * δ) :=
    fun x ↦ exists_local_continuous_sandwich hM hδ_pos (hKcont x)
  choose U a b hUo hxU hab hgap using hloc
  have hKsub : K ⊆ ⋃ x : K, U x := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hUo hKsub
  obtain ⟨u₁, u₂, hu_bnd, hu_gap⟩ := exists_finite_continuous_sandwich hM U a b hab hgap s
  refine ⟨u₁, u₂, fun y ↦ ⟨(hu_bnd y).2.1, (hu_bnd y).2.2.1⟩, ?_⟩
  have hdom : ∀ y, u₂ y - u₁ y ≤
      K.indicator (fun _ ↦ 2 * δ) y + V.indicator (fun _ ↦ 2 * M) y := by
    intro y
    by_cases hyK : y ∈ K
    · have hyV : y ∉ V := hyK
      simp only [Set.indicator_of_mem hyK, Set.indicator_of_notMem hyV, add_zero]
      exact hu_gap y (hs hyK)
    · have hyV : y ∈ V := by simpa [K] using hyK
      simp only [Set.indicator_of_notMem hyK, Set.indicator_of_mem hyV, zero_add]
      linarith [(hu_bnd y).1, (hu_bnd y).2.2.2]
  have hint1 : Integrable (fun y ↦ u₂ y - u₁ y) μ :=
    (u₂.continuous.sub u₁.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintK : Integrable (K.indicator fun _ ↦ 2 * δ) μ :=
    (integrable_const (2 * δ)).indicator hVo.isClosed_compl.measurableSet
  have hintV : Integrable (V.indicator fun _ ↦ 2 * M) μ :=
    (integrable_const (2 * M)).indicator hVo.measurableSet
  have hle : ∫ y, (u₂ y - u₁ y) ∂μ ≤ μ.real K * (2 * δ) + μ.real V * (2 * M) := by
    calc ∫ y, (u₂ y - u₁ y) ∂μ
        ≤ ∫ y, (K.indicator (fun _ ↦ 2 * δ) y + V.indicator (fun _ ↦ 2 * M) y) ∂μ :=
          integral_mono hint1 (hintK.add hintV) hdom
      _ = (∫ y, K.indicator (fun _ ↦ 2 * δ) y ∂μ) +
            (∫ y, V.indicator (fun _ ↦ 2 * M) y ∂μ) :=
          integral_add hintK hintV
      _ = μ.real K * (2 * δ) + μ.real V * (2 * M) := by
          rw [integral_indicator hVo.isClosed_compl.measurableSet,
            integral_indicator hVo.measurableSet,
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hK_lt : μ.real K * (2 * δ) < ε / 2 := by
    have hK_le : μ.real K ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ K)
    have h1 : μ.real K * (2 * δ) ≤ μ.real Set.univ * (2 * δ) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    have h2 : μ.real Set.univ * (2 * δ) < (μ.real Set.univ + 1) * (2 * δ) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    have h3 : (μ.real Set.univ + 1) * (2 * δ) = ε / 2 := by
      have hne : μ.real Set.univ + 1 ≠ 0 := by
        linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
      dsimp [δ]
      field_simp [hne]
      ring
    linarith
  have hV_lt : μ.real V * (2 * M) < ε / 2 := by
    have hV_real : μ.real V < η := ENNReal.toReal_lt_of_lt_ofReal hμV
    have h1 : μ.real V * (2 * M) < η * (2 * M) :=
      mul_lt_mul_of_pos_right hV_real (by positivity)
    have h2 : η * (2 * M) = ε / 2 := by
      dsimp [η]
      field_simp [hM_pos.ne']
      ring
    linarith
  linarith

/-- A real-valued function on a compact Hausdorff space is Riemann integrable with respect to a
finite outer regular Borel measure if and only if it can be sandwiched between continuous functions
whose difference has arbitrarily small integral. -/
theorem isRiemannIntegrable_real_iff_continuous_sandwich (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] (v : X → ℝ) :
    IsRiemannIntegrable μ v ↔
      ∀ ε > 0, ∃ u₁ u₂ : C(X, ℝ),
        (∀ x, u₁ x ≤ v x ∧ v x ≤ u₂ x) ∧ ∫ x, (u₂ x - u₁ x) ∂μ < ε :=
  ⟨fun hv _ hε ↦ isRiemannIntegrable_real_imp_continuous_sandwich μ hv hε,
    isRiemannIntegrable_real_of_continuous_sandwich μ⟩

end ContinuousSandwichCharacterization

section EquidistributionTransfer

private lemma intervalIntegrable_comp_of_isBounded {X E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → X} {u : X → E} (hbdd : Bornology.IsBounded (Set.range u))
    (hmeas : AEStronglyMeasurable (fun t ↦ u (γ t)) volume) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ u (γ t)) volume a b := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  rw [intervalIntegrable_iff]
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by simp [Real.volume_uIoc]⟩
  exact Integrable.of_bound hmeas.restrict C (Eventually.of_forall fun t ↦ hC _ ⟨γ t, rfl⟩)

private lemma tendsto_complex_of_re_im {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {γ : ℝ → X} {u : X → ℂ} (hu : IsRiemannIntegrable μ u)
    (hmeas : AEStronglyMeasurable (fun t ↦ u (γ t)) volume)
    (a b c : ℝ → ℝ)
    (hre : Tendsto (fun T : ℝ ↦ c T • ∫ t in a T..b T, (u (γ t)).re) atTop
      (𝓝 (∫ x, (u x).re ∂μ)))
    (him : Tendsto (fun T : ℝ ↦ c T • ∫ t in a T..b T, (u (γ t)).im) atTop
      (𝓝 (∫ x, (u x).im ∂μ))) :
    Tendsto (fun T : ℝ ↦ c T • ∫ t in a T..b T, u (γ t)) atTop (𝓝 (∫ x, u x ∂μ)) := by
  have hlim : Tendsto
      (fun T : ℝ ↦ ((c T • ∫ t in a T..b T, (u (γ t)).re : ℝ) : ℂ) +
        ((c T • ∫ t in a T..b T, (u (γ t)).im : ℝ) : ℂ) * Complex.I)
      atTop
      (𝓝 (((∫ x, (u x).re ∂μ : ℝ) : ℂ) + ((∫ x, (u x).im ∂μ : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul tendsto_const_nhds)
  have hu_int : Integrable u μ := hu.integrable
  have hre_int : (∫ x, (u x).re ∂μ) = (∫ x, u x ∂μ).re :=
    Complex.reCLM.integral_comp_comm hu_int
  have him_int : (∫ x, (u x).im ∂μ) = (∫ x, u x ∂μ).im :=
    Complex.imCLM.integral_comp_comm hu_int
  have hrhs : (((∫ x, (u x).re ∂μ : ℝ) : ℂ) + ((∫ x, (u x).im ∂μ : ℝ) : ℂ) * Complex.I) =
      ∫ x, u x ∂μ := by
    rw [hre_int, him_int, Complex.re_add_im]
  have hlhs : (fun T : ℝ ↦ ((c T • ∫ t in a T..b T, (u (γ t)).re : ℝ) : ℂ) +
      ((c T • ∫ t in a T..b T, (u (γ t)).im : ℝ) : ℂ) * Complex.I) =
      (fun T : ℝ ↦ c T • ∫ t in a T..b T, u (γ t)) := by
    funext T
    have hintT := intervalIntegrable_comp_of_isBounded hu.isBounded hmeas (a T) (b T)
    have hreT : (∫ t in a T..b T, (u (γ t)).re) = (∫ t in a T..b T, u (γ t)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hintT
    have himT : (∫ t in a T..b T, (u (γ t)).im) = (∫ t in a T..b T, u (γ t)).im :=
      Complex.imCLM.intervalIntegral_comp_comm hintT
    rw [hreT, himT, smul_eq_mul, smul_eq_mul, Complex.real_smul]
    push_cast
    calc (c T : ℂ) * ((∫ t in a T..b T, u (γ t)).re : ℂ) +
          (c T : ℂ) * ((∫ t in a T..b T, u (γ t)).im : ℂ) * Complex.I
        = (c T : ℂ) * (((∫ t in a T..b T, u (γ t)).re : ℂ) +
            ((∫ t in a T..b T, u (γ t)).im : ℂ) * Complex.I) := by ring
      _ = (c T : ℂ) * ∫ t in a T..b T, u (γ t) := by rw [Complex.re_add_im]
  rwa [hlhs, hrhs] at hlim

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private lemma tendsto_of_sandwich_real (μ : Measure X) [IsFiniteMeasure μ] [μ.OuterRegular]
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v)
    (A : C(X, ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (hcont : ∀ f : C(X, ℝ), Tendsto (A f) atTop (𝓝 (∫ x, f x ∂μ)))
    (hmono : ∀ u₁ u₂ : C(X, ℝ), (∀ x, u₁ x ≤ v x ∧ v x ≤ u₂ x) →
      ∀ᶠ T in atTop, A u₁ T ≤ F T ∧ F T ≤ A u₂ T) :
    Tendsto F atTop (𝓝 (∫ x, v x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u₁, u₂, huv, hgap⟩ :=
    (isRiemannIntegrable_real_iff_continuous_sandwich μ v).mp hv (ε / 2) (half_pos hε)
  have hu₁_int : Integrable u₁ μ :=
    u₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu₂_int : Integrable u₂ μ :=
    u₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv_int : Integrable v μ := hv.integrable
  have hle1 : ∫ x, u₁ x ∂μ ≤ ∫ x, v x ∂μ := integral_mono hu₁_int hv_int fun x ↦ (huv x).1
  have hle2 : ∫ x, v x ∂μ ≤ ∫ x, u₂ x ∂μ := integral_mono hv_int hu₂_int fun x ↦ (huv x).2
  have hdiff : ∫ x, u₂ x ∂μ - ∫ x, u₁ x ∂μ < ε / 2 := by
    rwa [← integral_sub hu₂_int hu₁_int]
  have hA1 : ∀ᶠ T in atTop, dist (A u₁ T) (∫ x, u₁ x ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont u₁) (ε / 2) (half_pos hε)
  have hA2 : ∀ᶠ T in atTop, dist (A u₂ T) (∫ x, u₂ x ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont u₂) (ε / 2) (half_pos hε)
  filter_upwards [hmono u₁ u₂ huv, hA1, hA2] with T hT hT1 hT2
  rw [Real.dist_eq, abs_lt] at hT1 hT2 ⊢
  constructor <;> linarith

/-- Transfers one-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from continuous functions to real-valued Riemann integrable observables whose pullback along `γ` is
almost everywhere strongly measurable. -/
theorem tendsto_oneSided_of_isRiemannIntegrable_real (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v)
    (hmeas : AEStronglyMeasurable (fun t ↦ v (γ t)) volume) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, v (γ t)) atTop (𝓝 (∫ x, v x ∂μ)) := by
  refine tendsto_of_sandwich_real μ hv
    (fun f T ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (γ t))
    (fun T ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, v (γ t)) hcont ?_
  intro u₁ u₂ huv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h1 : IntervalIntegrable (fun t ↦ u₁ (γ t)) volume 0 T :=
    (u₁.continuous.comp hγ).intervalIntegrable 0 T
  have hv_int : IntervalIntegrable (fun t ↦ v (γ t)) volume 0 T :=
    intervalIntegrable_comp_of_isBounded hv.isBounded hmeas 0 T
  have h2 : IntervalIntegrable (fun t ↦ u₂ (γ t)) volume 0 T :=
    (u₂.continuous.comp hγ).intervalIntegrable 0 T
  have hle1 := intervalIntegral.integral_mono_on hT.le h1 hv_int fun t _ ↦ (huv (γ t)).1
  have hle2 := intervalIntegral.integral_mono_on hT.le hv_int h2 fun t _ ↦ (huv (γ t)).2
  have hTinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  exact ⟨mul_le_mul_of_nonneg_left hle1 hTinv, mul_le_mul_of_nonneg_left hle2 hTinv⟩

/-- Transfers one-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from real-valued continuous functions to complex-valued Riemann integrable observables whose
pullback along `γ` is almost everywhere strongly measurable. -/
theorem tendsto_oneSided_of_isRiemannIntegrable_complex (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {u : X → ℂ} (hu : IsRiemannIntegrable μ u)
    (hmeas : AEStronglyMeasurable (fun t ↦ u (γ t)) volume) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, u (γ t)) atTop (𝓝 (∫ x, u x ∂μ)) :=
  tendsto_complex_of_re_im μ hu hmeas (fun _ ↦ 0) id (fun T ↦ T⁻¹)
    (tendsto_oneSided_of_isRiemannIntegrable_real μ hγ hcont hu.re
      (Complex.continuous_re.comp_aestronglyMeasurable hmeas))
    (tendsto_oneSided_of_isRiemannIntegrable_real μ hγ hcont hu.im
      (Complex.continuous_im.comp_aestronglyMeasurable hmeas))

/-- Transfers two-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from continuous functions to real-valued Riemann integrable observables whose pullback along `γ` is
almost everywhere strongly measurable. -/
theorem tendsto_twoSided_of_isRiemannIntegrable_real (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v)
    (hmeas : AEStronglyMeasurable (fun t ↦ v (γ t)) volume) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, v (γ t)) atTop (𝓝 (∫ x, v x ∂μ)) := by
  refine tendsto_of_sandwich_real μ hv
    (fun f T ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f (γ t))
    (fun T ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, v (γ t)) hcont ?_
  intro u₁ u₂ huv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hleT : -T ≤ T := by linarith
  have h1 : IntervalIntegrable (fun t ↦ u₁ (γ t)) volume (-T) T :=
    (u₁.continuous.comp hγ).intervalIntegrable (-T) T
  have hv_int : IntervalIntegrable (fun t ↦ v (γ t)) volume (-T) T :=
    intervalIntegrable_comp_of_isBounded hv.isBounded hmeas (-T) T
  have h2 : IntervalIntegrable (fun t ↦ u₂ (γ t)) volume (-T) T :=
    (u₂.continuous.comp hγ).intervalIntegrable (-T) T
  have hle1 := intervalIntegral.integral_mono_on hleT h1 hv_int fun t _ ↦ (huv (γ t)).1
  have hle2 := intervalIntegral.integral_mono_on hleT hv_int h2 fun t _ ↦ (huv (γ t)).2
  have hTinv : 0 ≤ (2 * T)⁻¹ := inv_nonneg.mpr (by positivity)
  exact ⟨mul_le_mul_of_nonneg_left hle1 hTinv, mul_le_mul_of_nonneg_left hle2 hTinv⟩

/-- Transfers two-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from real-valued continuous functions to complex-valued Riemann integrable observables whose
pullback along `γ` is almost everywhere strongly measurable. -/
theorem tendsto_twoSided_of_isRiemannIntegrable_complex (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {u : X → ℂ} (hu : IsRiemannIntegrable μ u)
    (hmeas : AEStronglyMeasurable (fun t ↦ u (γ t)) volume) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u (γ t)) atTop (𝓝 (∫ x, u x ∂μ)) :=
  tendsto_complex_of_re_im μ hu hmeas (fun T ↦ -T) id (fun T ↦ (2 * T)⁻¹)
    (tendsto_twoSided_of_isRiemannIntegrable_real μ hγ hcont hu.re
      (Complex.continuous_re.comp_aestronglyMeasurable hmeas))
    (tendsto_twoSided_of_isRiemannIntegrable_real μ hγ hcont hu.im
      (Complex.continuous_im.comp_aestronglyMeasurable hmeas))

private lemma tendsto_lintegral_of_sandwich_nonneg (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (a b c : ℝ → ℝ) (hab : ∀ᶠ T in atTop, a T ≤ b T) (hc : ∀ᶠ T in atTop, 0 ≤ c T)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ c T • ∫ t in a T..b T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v) (hv_nonneg : ∀ x, 0 ≤ v x) :
    Tendsto
      (fun T : ℝ ↦ c T * (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal)
      atTop (𝓝 (∫ x, v x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u₁₀, u₂, huv₀, hgap₀⟩ :=
    (isRiemannIntegrable_real_iff_continuous_sandwich μ v).mp hv (ε / 2) (half_pos hε)
  let u₁ : C(X, ℝ) := u₁₀ ⊔ 0
  have hu₁_nonneg : ∀ x, 0 ≤ u₁ x := fun x ↦ le_max_right _ _
  have huv : ∀ x, u₁ x ≤ v x ∧ v x ≤ u₂ x :=
    fun x ↦ ⟨max_le (huv₀ x).1 (hv_nonneg x), (huv₀ x).2⟩
  have hu₂_nonneg : ∀ x, 0 ≤ u₂ x := fun x ↦ (hv_nonneg x).trans (huv x).2
  have hu₁₀_int : Integrable u₁₀ μ :=
    u₁₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu₁_int : Integrable u₁ μ :=
    u₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu₂_int : Integrable u₂ μ :=
    u₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv_int : Integrable v μ := hv.integrable
  have hle1 : ∫ x, u₁ x ∂μ ≤ ∫ x, v x ∂μ := integral_mono hu₁_int hv_int fun x ↦ (huv x).1
  have hle2 : ∫ x, v x ∂μ ≤ ∫ x, u₂ x ∂μ := integral_mono hv_int hu₂_int fun x ↦ (huv x).2
  have hdiff : ∫ x, u₂ x ∂μ - ∫ x, u₁ x ∂μ < ε / 2 := by
    have hle_u₁ : ∫ x, u₁₀ x ∂μ ≤ ∫ x, u₁ x ∂μ :=
      integral_mono hu₁₀_int hu₁_int fun x ↦ le_max_left _ _
    have hgap' : ∫ x, u₂ x ∂μ - ∫ x, u₁₀ x ∂μ < ε / 2 := by
      rwa [← integral_sub hu₂_int hu₁₀_int]
    linarith
  have hA1 : ∀ᶠ T in atTop,
      dist (c T • ∫ t in a T..b T, u₁ (γ t)) (∫ x, u₁ x ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont u₁) (ε / 2) (half_pos hε)
  have hA2 : ∀ᶠ T in atTop,
      dist (c T • ∫ t in a T..b T, u₂ (γ t)) (∫ x, u₂ x ∂μ) < ε / 2 :=
    Metric.tendsto_nhds.mp (hcont u₂) (ε / 2) (half_pos hε)
  filter_upwards [hab, hc, hA1, hA2] with T hTab hcT hT1 hT2
  have hlin_eq : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) →
      (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (f (γ t))) =
        ENNReal.ofReal (∫ t in a T..b T, f (γ t)) := by
    intro f hf
    have hf_int : IntegrableOn (fun t ↦ f (γ t)) (Set.Ioc (a T) (b T)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hTab).mp
        ((f.continuous.comp hγ).intervalIntegrable (a T) (b T))
    rw [intervalIntegral.integral_of_le hTab,
      ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun t ↦ hf (γ t))]
  have hlin1 : ∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (u₁ (γ t)) ≤
      ∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t)) :=
    lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (huv (γ t)).1
  have hlin2 : ∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t)) ≤
      ∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (u₂ (γ t)) :=
    lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (huv (γ t)).2
  have hfin2 : (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (u₂ (γ t))) ≠ ⊤ := by
    rw [hlin_eq u₂ hu₂_nonneg]
    exact ENNReal.ofReal_ne_top
  have hfinv : (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2 hlin2
  have htoReal1 : ∫ t in a T..b T, u₁ (γ t) ≤
      (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal := by
    have hnn : 0 ≤ ∫ t in a T..b T, u₁ (γ t) :=
      intervalIntegral.integral_nonneg hTab fun t _ ↦ hu₁_nonneg (γ t)
    calc ∫ t in a T..b T, u₁ (γ t)
        = (ENNReal.ofReal (∫ t in a T..b T, u₁ (γ t))).toReal :=
          (ENNReal.toReal_ofReal hnn).symm
      _ = (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (u₁ (γ t))).toReal := by
          rw [hlin_eq u₁ hu₁_nonneg]
      _ ≤ (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal :=
          ENNReal.toReal_mono hfinv hlin1
  have htoReal2 : (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal ≤
      ∫ t in a T..b T, u₂ (γ t) := by
    have hnn : 0 ≤ ∫ t in a T..b T, u₂ (γ t) :=
      intervalIntegral.integral_nonneg hTab fun t _ ↦ hu₂_nonneg (γ t)
    calc (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal
        ≤ (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (u₂ (γ t))).toReal :=
          ENNReal.toReal_mono hfin2 hlin2
      _ = (ENNReal.ofReal (∫ t in a T..b T, u₂ (γ t))).toReal := by
          rw [hlin_eq u₂ hu₂_nonneg]
      _ = ∫ t in a T..b T, u₂ (γ t) := ENNReal.toReal_ofReal hnn
  have havg1 : c T • ∫ t in a T..b T, u₁ (γ t) ≤
      c T * (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal :=
    mul_le_mul_of_nonneg_left htoReal1 hcT
  have havg2 : c T * (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t))).toReal ≤
      c T • ∫ t in a T..b T, u₂ (γ t) :=
    mul_le_mul_of_nonneg_left htoReal2 hcT
  rw [Real.dist_eq, abs_lt] at hT1 hT2 ⊢
  constructor <;> linarith

/-- Transfers one-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from continuous functions to nonnegative real-valued Riemann integrable observables via the
lower Lebesgue integral, without assuming measurability of `v ∘ γ`. -/
theorem tendsto_oneSided_lintegral_of_isRiemannIntegrable_nonneg (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v) (hv_nonneg : ∀ x, 0 ≤ v x) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * (∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (v (γ t))).toReal)
      atTop (𝓝 (∫ x, v x ∂μ)) :=
  tendsto_lintegral_of_sandwich_nonneg μ hγ (fun _ ↦ 0) id (fun T ↦ T⁻¹)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ hT.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ inv_nonneg.mpr hT.le)
    hcont hv hv_nonneg

/-- Transfers two-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from continuous functions to nonnegative real-valued Riemann integrable observables via the
lower Lebesgue integral, without assuming measurability of `v ∘ γ`. -/
theorem tendsto_twoSided_lintegral_of_isRiemannIntegrable_nonneg (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v) (hv_nonneg : ∀ x, 0 ≤ v x) :
    Tendsto
      (fun T : ℝ ↦ (2 * T)⁻¹ * (∫⁻ t in Set.Ioc (-T) T, ENNReal.ofReal (v (γ t))).toReal)
      atTop (𝓝 (∫ x, v x ∂μ)) :=
  tendsto_lintegral_of_sandwich_nonneg μ hγ (fun T ↦ -T) (fun T ↦ T) (fun T ↦ (2 * T)⁻¹)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ by linarith)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ inv_nonneg.mpr (by positivity))
    hcont hv hv_nonneg

private lemma tendsto_lintegral_of_sandwich_real (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (a b c : ℝ → ℝ) (hab : ∀ᶠ T in atTop, a T ≤ b T) (hc : ∀ᶠ T in atTop, 0 ≤ c T)
    (hconst : Tendsto (fun T : ℝ ↦ c T • ∫ _ in a T..b T, (1 : ℝ)) atTop (𝓝 1))
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ c T • ∫ t in a T..b T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    Tendsto
        (fun T : ℝ ↦
          c T * (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (v (γ t) + M)).toReal - M)
        atTop (𝓝 (∫ x, v x ∂μ)) ∧
      Tendsto
        (fun T : ℝ ↦
          M - c T * (∫⁻ t in Set.Ioc (a T) (b T), ENNReal.ofReal (M - v (γ t))).toReal)
        atTop (𝓝 (∫ x, v x ∂μ)) := by
  have h1_int : ∫ _ : X, (1 : ℝ) ∂μ = 1 :=
    tendsto_nhds_unique (hcont (ContinuousMap.const X 1)) hconst
  have hM_int : ∫ _ : X, M ∂μ = M := by
    calc ∫ _ : X, M ∂μ = M • ∫ _ : X, (1 : ℝ) ∂μ := by
          rw [← integral_smul]
          simp [smul_eq_mul]
      _ = M := by rw [h1_int, smul_eq_mul, mul_one]
  have hpos := tendsto_lintegral_of_sandwich_nonneg μ hγ a b c hab hc hcont
    (hv.add (isRiemannIntegrable_const μ M)) fun x ↦ by linarith [(abs_le.mp (hM x)).1]
  have hneg := tendsto_lintegral_of_sandwich_nonneg μ hγ a b c hab hc hcont
    ((isRiemannIntegrable_const μ M).sub hv) fun x ↦ by linarith [(abs_le.mp (hM x)).2]
  have hv_int : Integrable v μ := hv.integrable
  have hc_int : Integrable (fun _ : X ↦ M) μ := integrable_const M
  have hint_pos : ∫ x, (v x + M) ∂μ = ∫ x, v x ∂μ + M := by
    rw [integral_add hv_int hc_int, hM_int]
  have hint_neg : ∫ x, (M - v x) ∂μ = M - ∫ x, v x ∂μ := by
    rw [integral_sub hc_int hv_int, hM_int]
  rw [hint_pos] at hpos
  rw [hint_neg] at hneg
  refine ⟨?_, ?_⟩
  · simpa only [add_sub_cancel_right] using hpos.sub_const M
  · simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := M)).sub hneg

/-- Transfers one-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from continuous functions to arbitrary real-valued Riemann integrable observables via shifted
lower and upper Lebesgue integrals, requiring no measurability assumption on `v` or `v ∘ γ`. -/
theorem tendsto_oneSided_lintegral_of_isRiemannIntegrable_real (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    Tendsto
        (fun T : ℝ ↦
          T⁻¹ * (∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (v (γ t) + M)).toReal - M)
        atTop (𝓝 (∫ x, v x ∂μ)) ∧
      Tendsto
        (fun T : ℝ ↦
          M - T⁻¹ * (∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (M - v (γ t))).toReal)
        atTop (𝓝 (∫ x, v x ∂μ)) := by
  refine tendsto_lintegral_of_sandwich_real μ hγ (fun _ ↦ 0) (fun T ↦ T) (fun T ↦ T⁻¹)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ hT.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ inv_nonneg.mpr hT.le) ?_ hcont hv hM
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp [intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel₀ hT.ne']

/-- Transfers two-sided continuous-time equidistribution limits along a continuous trajectory `γ`
from continuous functions to arbitrary real-valued Riemann integrable observables via shifted
lower and upper Lebesgue integrals, requiring no measurability assumption on `v` or `v ∘ γ`. -/
theorem tendsto_twoSided_lintegral_of_isRiemannIntegrable_real (μ : Measure X)
    [IsFiniteMeasure μ] [μ.OuterRegular] {γ : ℝ → X} (hγ : Continuous γ)
    (hcont : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f (γ t)) atTop (𝓝 (∫ x, f x ∂μ)))
    {v : X → ℝ} (hv : IsRiemannIntegrable μ v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    Tendsto
        (fun T : ℝ ↦
          (2 * T)⁻¹ * (∫⁻ t in Set.Ioc (-T) T, ENNReal.ofReal (v (γ t) + M)).toReal - M)
        atTop (𝓝 (∫ x, v x ∂μ)) ∧
      Tendsto
        (fun T : ℝ ↦
          M - (2 * T)⁻¹ * (∫⁻ t in Set.Ioc (-T) T, ENNReal.ofReal (M - v (γ t))).toReal)
        atTop (𝓝 (∫ x, v x ∂μ)) := by
  refine tendsto_lintegral_of_sandwich_real μ hγ (fun T ↦ -T) (fun T ↦ T) (fun T ↦ (2 * T)⁻¹)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ by linarith)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ inv_nonneg.mpr (by positivity)) ?_
    hcont hv hM
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
  field_simp [hT.ne']
  ring

end EquidistributionTransfer

end MeasureTheory
