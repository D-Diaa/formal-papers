module

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import TauCeti.Probability.Process.Predictable.Measure
public import Mathlib.Probability.Process.Stopping

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Predictable Integral Identity for Bounded Counting Processes

Develops the finite-horizon jump measure on the predictable `σ`-algebra `ℱ.predictable` induced
by a finite family of stopping times `τ : ℕ → Ω → WithTop ℝ≥0`, establishes its `withDensity`
representation with respect to `ℱ.predictableMeasure P T` when the bounded jump count admits a
predictable stochastic intensity `r`, and deduces the predictability compensator expectation
formula for bounded strongly predictable integrands.

## Main declarations

- `ProbabilityTheory.boundedJumpCount`, `ProbabilityTheory.boundedJumpCount_zero_of_pos`,
  `ProbabilityTheory.boundedJumpCount_coe_nnreal`, `ProbabilityTheory.boundedJumpCount_le`
- `ProbabilityTheory.boundedJumpMeasure`, `ProbabilityTheory.integral_boundedJumpMeasure_eq`
- `ProbabilityTheory.boundedJumpMeasure_eq_withDensity_predictableMeasure`
- `ProbabilityTheory.integral_orderlyJumpSum_eq_integral_intensity`
- `ProbabilityTheory.exists_nontrivial_boundedJumpMeasure_witness`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section BoundedJumpCount

variable {Ω : Type*}

/-- Bounded counting process `N_t^(n)(ω) = ∑_{k < n} 1_{0 ≤ t, τ_k(ω) ≤ t}` for the first `n`
epochs `τ : ℕ → Ω → WithTop ℝ≥0` evaluated at real time `t : ℝ`. -/
@[expose] def boundedJumpCount (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    if 0 ≤ t ∧ τ k ω ≤ (Real.toNNReal t : WithTop ℝ≥0) then (1 : ℝ) else 0

/-- Defining equation for `boundedJumpCount`. -/
theorem boundedJumpCount_def (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) :
    boundedJumpCount n τ = fun t ω ↦
      ∑ k ∈ Finset.range n,
        if 0 ≤ t ∧ τ k ω ≤ (Real.toNNReal t : WithTop ℝ≥0) then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `boundedJumpCount`. -/
@[simp, grind =] theorem boundedJumpCount_apply (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0)
    (t : ℝ) (ω : Ω) :
    boundedJumpCount n τ t ω =
      ∑ k ∈ Finset.range n,
        if 0 ≤ t ∧ τ k ω ≤ (Real.toNNReal t : WithTop ℝ≥0) then (1 : ℝ) else 0 := rfl

/-- When all first `n` epochs are strictly positive at `ω`, `boundedJumpCount n τ 0 ω = 0`. -/
theorem boundedJumpCount_zero_of_pos {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hτ : ∀ k < n, 0 < τ k ω) : boundedJumpCount n τ 0 ω = 0 := by
  rw [boundedJumpCount_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hpos : (0 : WithTop ℝ≥0) < τ k ω := hτ k (Finset.mem_range.mp hk)
  simp [not_le.mpr hpos]

/-- Evaluation of `boundedJumpCount` at a non-negative time `t : ℝ≥0`. -/
theorem boundedJumpCount_coe_nnreal (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    boundedJumpCount n τ (t : ℝ) ω =
      ∑ k ∈ Finset.range n, if τ k ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  rw [boundedJumpCount_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [NNReal.coe_nonneg, Real.toNNReal_coe, true_and]

/-- Non-negativity of `boundedJumpCount`. -/
theorem boundedJumpCount_nonneg (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (t : ℝ) (ω : Ω) :
    0 ≤ boundedJumpCount n τ t ω := by
  rw [boundedJumpCount_apply]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Upper bound `boundedJumpCount n τ t ω ≤ n`. -/
theorem boundedJumpCount_le (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (t : ℝ) (ω : Ω) :
    boundedJumpCount n τ t ω ≤ n := by
  rw [boundedJumpCount_apply]
  calc ∑ k ∈ Finset.range n,
        (if 0 ≤ t ∧ τ k ω ≤ (Real.toNNReal t : WithTop ℝ≥0) then (1 : ℝ) else 0)
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = n := by simp

end BoundedJumpCount

section BoundedJumpMeasure

private def jumpPair {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (k : ℕ) (ω : Ω) : ℝ≥0 × Ω :=
  ((τ k ω).untopD 0, ω)

private def jumpWindow {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (k : ℕ) (T : ℝ≥0) : Set Ω :=
  {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)}

private lemma measurable_jumpPair_predictable {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {τ : ℕ → Ω → WithTop ℝ≥0} {k : ℕ} (hτ : IsStoppingTime ℱ (τ k)) :
    Measurable[m, ℱ.predictable] (jumpPair τ k) :=
  ((hτ.measurable'.untopD 0).prodMk measurable_id).mono le_rfl ℱ.predictable_le_prod

private lemma measurableSet_jumpWindow {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {τ : ℕ → Ω → WithTop ℝ≥0} {k : ℕ} (hτ : IsStoppingTime ℱ (τ k))
    (T : ℝ≥0) : MeasurableSet[m] (jumpWindow τ k T) :=
  hτ.measurable' (measurableSet_Ioc (a := (0 : WithTop ℝ≥0)) (b := (T : WithTop ℝ≥0)))

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : Integrable f (∑ i ∈ s, μ i) :=
      integrable_finset_sum_measure s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_finset_sum_apply {α ι : Type*} {m : MeasurableSpace α}
    (s : Finset ι) (μ : ι → @Measure α m) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Finite-horizon jump measure on `ℱ.predictable` induced by the first `n` jump epochs `τ k`
restricted to `(0, T]`. -/
@[expose] def boundedJumpMeasure {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m)
    (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (P : Measure Ω) (T : ℝ≥0) :
    @Measure (ℝ≥0 × Ω) ℱ.predictable :=
  ∑ k ∈ Finset.range n,
    @Measure.map Ω (ℝ≥0 × Ω) m ℱ.predictable (fun ω ↦ ((τ k ω).untopD 0, ω))
      (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)})

/-- Defining equation for `boundedJumpMeasure`. -/
theorem boundedJumpMeasure_def {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m)
    (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (P : Measure Ω) (T : ℝ≥0) :
    boundedJumpMeasure ℱ n τ P T =
      ∑ k ∈ Finset.range n,
        @Measure.map Ω (ℝ≥0 × Ω) m ℱ.predictable (fun ω ↦ ((τ k ω).untopD 0, ω))
          (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)}) := rfl

/-- Evaluation of `boundedJumpMeasure` on a predictable set `A` when `τ k` are stopping times
for `k < n`. -/
theorem boundedJumpMeasure_apply {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m)
    (n : ℕ) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : ∀ k < n, IsStoppingTime ℱ (τ k)) (P : Measure Ω)
    (T : ℝ≥0) {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[ℱ.predictable] A) :
    boundedJumpMeasure ℱ n τ P T A =
      ∑ k ∈ Finset.range n,
        P ({ω | ((τ k ω).untopD 0, ω) ∈ A} ∩ {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)}) := by
  rw [boundedJumpMeasure_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_st := hτ k (Finset.mem_range.mp hk)
  have hmeas : Measurable[m, ℱ.predictable] (fun ω ↦ ((τ k ω).untopD 0, ω)) :=
    measurable_jumpPair_predictable hk_st
  rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA)]
  rfl

/-- `boundedJumpMeasure` is a finite measure whenever `P` is a finite measure. -/
instance instIsFiniteMeasureBoundedJumpMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m) (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (P : Measure Ω)
    [IsFiniteMeasure P] (T : ℝ≥0) : IsFiniteMeasure (boundedJumpMeasure ℱ n τ P T) := by
  rw [boundedJumpMeasure_def]
  classical
  induction Finset.range n using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have : IsFiniteMeasure (@Measure.map Ω (ℝ≥0 × Ω) m ℱ.predictable
        (fun ω ↦ ((τ k ω).untopD 0, ω))
        (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)})) :=
      @Measure.isFiniteMeasure_map Ω (ℝ≥0 × Ω) ℱ.predictable m
        (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)}) _ _
    infer_instance

/-- Integration against `boundedJumpMeasure` evaluates a bounded predictable integrand along the
jump epochs in `(0, T]`. -/
theorem integral_boundedJumpMeasure_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0} {P : Measure Ω}
    [IsFiniteMeasure P] (hτ : ∀ k < n, IsStoppingTime ℱ (τ k))
    {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[ℱ.predictable] H)
    (hH_bdd : ∃ C : ℝ, ∀ p, |H p| ≤ C) (T : ℝ≥0) :
    ∫ p, H p ∂boundedJumpMeasure ℱ n τ P T =
      ∫ ω, (∑ k ∈ Finset.range n,
        if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0, ω) else 0) ∂P := by
  obtain ⟨C, hC⟩ := hH_bdd
  have hsum_int : ∀ k ∈ Finset.range n,
      Integrable H (@Measure.map Ω (ℝ≥0 × Ω) m ℱ.predictable
        (fun ω ↦ ((τ k ω).untopD 0, ω))
        (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)})) := fun k _ ↦ by
    have : IsFiniteMeasure (@Measure.map Ω (ℝ≥0 × Ω) m ℱ.predictable
        (fun ω ↦ ((τ k ω).untopD 0, ω))
        (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)})) :=
      @Measure.isFiniteMeasure_map Ω (ℝ≥0 × Ω) ℱ.predictable m
        (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)}) _ _
    exact Integrable.of_bound hH.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact (hC p).trans (le_max_left C 0))
  have hterm_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦
      if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0, ω) else 0) P := by
    intro k hk
    have hk_st := hτ k (Finset.mem_range.mp hk)
    have hsm : StronglyMeasurable[m] (fun ω ↦
        if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0, ω) else 0) :=
      (hH.comp_measurable (measurable_jumpPair_predictable hk_st)).ite
        (measurableSet_jumpWindow hk_st T) stronglyMeasurable_const
    refine Integrable.of_bound hsm.aestronglyMeasurable (max C 0) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact (hC _).trans (le_max_left C 0)
    · simp
  rw [boundedJumpMeasure_def,
    @integral_finset_sum_measure (ℝ≥0 × Ω) ℕ ℱ.predictable (Finset.range n) _ H hsum_int]
  have hterm_eq : ∀ k ∈ Finset.range n,
      (∫ x, H x ∂@Measure.map Ω (ℝ≥0 × Ω) m ℱ.predictable (fun ω ↦ ((τ k ω).untopD 0, ω))
        (P.restrict {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)})) =
      ∫ ω, (if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0, ω) else 0) ∂P := by
    intro k hk
    have hk_st := hτ k (Finset.mem_range.mp hk)
    have hmeas : Measurable[m, ℱ.predictable] (fun ω ↦ ((τ k ω).untopD 0, ω)) :=
      measurable_jumpPair_predictable hk_st
    have hwin : MeasurableSet[m] {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)} :=
      measurableSet_jumpWindow hk_st T
    rw [@integral_map_of_stronglyMeasurable Ω ℝ _ _ m _ (ℝ≥0 × Ω) ℱ.predictable _ hmeas H hH,
      ← integral_indicator hwin]
    exact integral_congr_ae (ae_of_all P fun _ ↦ by simp only [Set.indicator]; convert rfl)
  rw [Finset.sum_congr rfl hterm_eq, ← integral_finset_sum_fun (Finset.range n) hterm_int]

end BoundedJumpMeasure

section DensityAndIdentity

private def predictableGenSet {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m) :
    Set (Set (ℝ≥0 × Ω)) :=
  {s | ∃ A, MeasurableSet[ℱ 0] A ∧ s = {0} ×ˢ A} ∪
    {s | ∃ i A, MeasurableSet[ℱ i] A ∧ s = Set.Ioi i ×ˢ A}

private lemma isPiSystem_predictableGenSet {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m) : IsPiSystem (predictableGenSet ℱ) := by
  rintro u (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    v (⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩) hne
  · refine Or.inl ⟨A ∩ B, hA.inter hB, ?_⟩
    ext p; simp only [mem_inter_iff, mem_prod, mem_singleton_iff]; tauto
  · obtain ⟨p, hpA, hpB⟩ := hne
    have hp0 : p.1 = 0 := hpA.1
    have hlt := mem_Ioi.mp hpB.1
    simp [hp0] at hlt
  · obtain ⟨p, hpA, hpB⟩ := hne
    have hp0 : p.1 = 0 := hpB.1
    have hlt := mem_Ioi.mp hpA.1
    simp [hp0] at hlt
  · refine Or.inr ⟨max i j, A ∩ B,
      (ℱ.mono (le_max_left i j) _ hA).inter (ℱ.mono (le_max_right i j) _ hB), ?_⟩
    ext p; simp only [mem_inter_iff, mem_prod, mem_Ioi, max_lt_iff]; tauto

private lemma boundedJumpCount_sub_coe_nnreal {Ω : Type*} (n : ℕ)
    (τ : ℕ → Ω → WithTop ℝ≥0) {i T : ℝ≥0} (hiT : i ≤ T) (ω : Ω) :
    boundedJumpCount n τ (T : ℝ) ω - boundedJumpCount n τ (i : ℝ) ω =
      ∑ k ∈ Finset.range n,
        ({ω' : Ω | (i : WithTop ℝ≥0) < τ k ω' ∧ τ k ω' ≤ (T : WithTop ℝ≥0)}.indicator
          (1 : Ω → ℝ) ω) := by
  rw [boundedJumpCount_coe_nnreal, boundedJumpCount_coe_nnreal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hT : τ k ω ≤ (T : WithTop ℝ≥0)
  · by_cases hi : τ k ω ≤ (i : WithTop ℝ≥0)
    · have hnot : ¬ ((i : WithTop ℝ≥0) < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)) :=
        fun h ↦ (not_lt.mpr hi) h.1
      simp only [hT, ↓reduceIte, hi]
      rw [Set.indicator_of_notMem hnot, sub_self]
    · have hmem : (i : WithTop ℝ≥0) < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) :=
        ⟨lt_of_not_ge hi, hT⟩
      simp only [hT, ↓reduceIte, hi]
      rw [Set.indicator_of_mem hmem, Pi.one_apply, sub_zero]
  · have hi : ¬ τ k ω ≤ (i : WithTop ℝ≥0) :=
      fun h ↦ hT (h.trans (WithTop.coe_le_coe.mpr hiT))
    have hnot : ¬ ((i : WithTop ℝ≥0) < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)) :=
      fun h ↦ hT h.2
    simp only [hT, ↓reduceIte, hi]
    rw [Set.indicator_of_notMem hnot, sub_self]

private lemma untopD_coe_of_le_coe {x : WithTop ℝ≥0} {T : ℝ≥0} (hT : x ≤ (T : WithTop ℝ≥0)) :
    ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · exact absurd hT (not_le.mpr (WithTop.coe_lt_top T))
  · obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp hx
    rfl

private lemma jumpWindow_inter_Ioi {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ≥0) (k : ℕ)
    (i T : ℝ≥0) (A : Set Ω) :
    {ω | ((τ k ω).untopD 0, ω) ∈ Set.Ioi i ×ˢ A} ∩
      {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)} =
      {ω | (i : WithTop ℝ≥0) < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)} ∩ A := by
  ext ω
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_Ioi]
  constructor
  · rintro ⟨⟨hi, hA⟩, _, hT⟩
    have hcoe := untopD_coe_of_le_coe hT
    refine ⟨⟨?_, hT⟩, hA⟩
    rw [← hcoe]; exact WithTop.coe_lt_coe.mpr hi
  · rintro ⟨⟨hi, hT⟩, hA⟩
    have hcoe := untopD_coe_of_le_coe hT
    have hi' : i < (τ k ω).untopD 0 := by rw [← WithTop.coe_lt_coe, hcoe]; exact hi
    exact ⟨⟨hi', hA⟩, lt_of_le_of_lt bot_le hi, hT⟩

private lemma lintegral_timeMeasure_Ioi_eq_Ioc {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {i T : ℝ≥0} :
    ∫⁻ t in Set.Ioi i, g (t : ℝ) ∂TauCeti.Probability.timeMeasure T =
      ∫⁻ u in Set.Ioc (i : ℝ) (T : ℝ), g u ∂volume := by
  rw [TauCeti.Probability.timeMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_comm (Set.Ioi i), Set.Ioc_inter_Ioi, max_eq_right zero_le,
    ← lintegral_indicator measurableSet_Ioc]
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (Measure.comap ((↑) : ℝ≥0 → ℝ) volume) =
      volume.restrict (Set.Ici (0 : ℝ)) := by
    rw [hemb.map_comap, NNReal.range_coe]
  have hcongr : (fun t : ℝ≥0 ↦ (Set.Ioc i T).indicator (fun s : ℝ≥0 ↦ g (s : ℝ)) t) =
      fun t : ℝ≥0 ↦ (Set.Ioc (i : ℝ) (T : ℝ)).indicator g (t : ℝ) := by
    ext t
    simp only [Set.indicator, Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [hcongr, ← lintegral_map (hg.indicator measurableSet_Ioc) hemb.measurable, hmap,
    lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc (i : ℝ) (T : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Ioc (i : ℝ) (T : ℝ) := by
    ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, and_iff_left_iff_imp]
    exact fun hu ↦ i.coe_nonneg.trans hu.1.le
  rw [hinter]

private lemma integral_timeMeasure_eq_setIntegral_Ioc {g : ℝ → ℝ} (hg : Measurable g)
    (T : ℝ≥0) :
    ∫ t : ℝ≥0, g (t : ℝ) ∂TauCeti.Probability.timeMeasure T =
      ∫ u in Set.Ioc (0 : ℝ) (T : ℝ), g u ∂volume := by
  rw [TauCeti.Probability.timeMeasure_def, ← integral_indicator measurableSet_Ioc]
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (Measure.comap ((↑) : ℝ≥0 → ℝ) volume) =
      volume.restrict (Set.Ici (0 : ℝ)) := by
    rw [hemb.map_comap, NNReal.range_coe]
  have hcongr : (fun t : ℝ≥0 ↦ (Set.Ioc (0 : ℝ≥0) T).indicator (fun s : ℝ≥0 ↦ g (s : ℝ)) t) =
      fun t : ℝ≥0 ↦ (Set.Ioc (0 : ℝ) (T : ℝ)).indicator g (t : ℝ) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ≥0) T
    · have ht' : (t : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) :=
        ⟨NNReal.coe_pos.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have ht' : (t : ℝ) ∉ Set.Ioc (0 : ℝ) (T : ℝ) :=
        fun h ↦ ht ⟨NNReal.coe_pos.mp h.1, NNReal.coe_le_coe.mp h.2⟩
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  rw [hcongr, ← integral_map_of_stronglyMeasurable hemb.measurable
      (hg.indicator measurableSet_Ioc).stronglyMeasurable, hmap,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ) (T : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Ioc (0 : ℝ) (T : ℝ) := by
    ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, and_iff_left_iff_imp]
    exact fun hu ↦ hu.1.le
  rw [hinter]

/-- **Predictable compensator density theorem**: if `P` is a probability measure, `τ k` are
stopping times for `k < n`, and `r` is a stochastic intensity of `boundedJumpCount n τ`
admitting a non-negative strongly predictable version `r_pred` on `ℝ≥0 × Ω`, then the finite-horizon
jump measure `boundedJumpMeasure ℱ n τ P T` equals `(ℱ.predictableMeasure P T).withDensity
(fun p ↦ ENNReal.ofReal (r_pred p.1 p.2))`. -/
theorem boundedJumpMeasure_eq_withDensity_predictableMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hτ : ∀ k < n, IsStoppingTime ℱ (τ k)) {r : ℝ → Ω → ℝ}
    (hr : IsStochasticIntensity
      ⟨fun t ↦ ℱ t.toNNReal, fun _ _ h ↦ ℱ.mono (Real.toNNReal_mono h), fun _ ↦ ℱ.le _⟩
      P (boundedJumpCount n τ) r)
    {r_pred : ℝ≥0 → Ω → ℝ} (hr_pred : IsStronglyPredictable ℱ r_pred)
    (hr_eq : ∀ (t : ℝ≥0) (ω : Ω), r_pred t ω = r (t : ℝ) ω)
    (hr_nonneg : ∀ (t : ℝ≥0) (ω : Ω), 0 ≤ r_pred t ω) (T : ℝ≥0) :
    boundedJumpMeasure ℱ n τ P T =
      (ℱ.predictableMeasure P T).withDensity (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2)) := by
  let ℱ_ℝ : Filtration ℝ m :=
    ⟨fun t ↦ ℱ t.toNNReal, fun _ _ h ↦ ℱ.mono (Real.toNNReal_mono h), fun _ ↦ ℱ.le _⟩
  have hr' : IsStochasticIntensity ℱ_ℝ P (boundedJumpCount n τ) r := hr
  have hr_pred_meas :
      Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (r_pred p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hr_pred.measurable
  have hgen : ∀ s ∈ predictableGenSet ℱ,
      boundedJumpMeasure ℱ n τ P T s =
        ((ℱ.predictableMeasure P T).withDensity
          (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2))) s := by
    rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · have hs_pred : MeasurableSet[ℱ.predictable] ({(0 : ℝ≥0)} ×ˢ A) :=
        measurableSet_predictable_singleton_bot_prod hA
      rw [boundedJumpMeasure_apply ℱ n hτ P T hs_pred, withDensity_apply _ hs_pred,
        @setLIntegral_measure_zero (ℝ≥0 × Ω) ℱ.predictable (ℱ.predictableMeasure P T)
          ({(0 : ℝ≥0)} ×ˢ A) (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2))
          (ℱ.predictableMeasure_singleton_zero_prod P T hA)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hemp : {ω | ((τ k ω).untopD 0, ω) ∈ ({(0 : ℝ≥0)} ×ˢ A)} ∩
          {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        rintro ⟨h0, _⟩ hpos hT
        have hcoe := untopD_coe_of_le_coe hT
        rw [← hcoe, h0, WithTop.coe_zero] at hpos
        exact lt_irrefl _ hpos
      rw [hemp, measure_empty]
    · have hs_pred : MeasurableSet[ℱ.predictable] (Set.Ioi i ×ˢ A) :=
        measurableSet_predictable_Ioi_prod hA
      rw [boundedJumpMeasure_apply ℱ n hτ P T hs_pred, withDensity_apply _ hs_pred]
      rcases le_or_gt T i with hTi | hiT
      · have hnull : ℱ.predictableMeasure P T (Set.Ioi i ×ˢ A) = 0 := by
          rw [ℱ.predictableMeasure_apply P T hs_pred, Measure.prod_prod]
          have htm : TauCeti.Probability.timeMeasure T (Set.Ioi i) = 0 := by
            rw [TauCeti.Probability.timeMeasure_apply T measurableSet_Ioi]
            have hemp : Set.Ioi i ∩ Set.Ioc 0 T = ∅ := by
              ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false]
              rintro ⟨hi, _, hT⟩; exact not_lt.mpr (hT.trans hTi) hi
            simp [hemp]
          rw [htm, zero_mul]
        rw [@setLIntegral_measure_zero (ℝ≥0 × Ω) ℱ.predictable (ℱ.predictableMeasure P T)
          (Set.Ioi i ×ˢ A) (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2)) hnull]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hemp : {ω | ((τ k ω).untopD 0, ω) ∈ Set.Ioi i ×ˢ A} ∩
            {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_Ioi, mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨hi, _⟩ _ hT
          have hcoe := untopD_coe_of_le_coe hT
          have hle : (τ k ω).untopD 0 ≤ T := by rw [← WithTop.coe_le_coe, hcoe]; exact hT
          exact not_lt.mpr (hle.trans hTi) hi
        rw [hemp, measure_empty]
      · have hA_m : MeasurableSet[m] A := ℱ.le i _ hA
        have hA_ℝ : MeasurableSet[ℱ_ℝ (i : ℝ)] A := by
          change MeasurableSet[ℱ (i : ℝ).toNNReal] A
          rw [Real.toNNReal_coe]; exact hA
        have hLHS : (∑ k ∈ Finset.range n,
            P ({ω | ((τ k ω).untopD 0, ω) ∈ Set.Ioi i ×ˢ A} ∩
              {ω | 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0)})) =
            ENNReal.ofReal (∫ ω in A,
              (boundedJumpCount n τ (T : ℝ) ω - boundedJumpCount n τ (i : ℝ) ω) ∂P) := by
          simp_rw [jumpWindow_inter_Ioi]
          have hterm_int : ∀ k ∈ Finset.range n, IntegrableOn
              ({ω' : Ω | (i : WithTop ℝ≥0) < τ k ω' ∧ τ k ω' ≤ (T : WithTop ℝ≥0)}.indicator
                (1 : Ω → ℝ)) A P := by
            intro k hk
            have hs_m : MeasurableSet[m]
                {ω' : Ω | (i : WithTop ℝ≥0) < τ k ω' ∧ τ k ω' ≤ (T : WithTop ℝ≥0)} :=
              (hτ k (Finset.mem_range.mp hk)).measurable'
                (measurableSet_Ioc (a := (i : WithTop ℝ≥0)) (b := (T : WithTop ℝ≥0)))
            exact ((integrable_const (1 : ℝ)).indicator hs_m).integrableOn
          have hcongr : ∫ ω in A,
              (boundedJumpCount n τ (T : ℝ) ω - boundedJumpCount n τ (i : ℝ) ω) ∂P =
              ∑ k ∈ Finset.range n, ∫ ω in A,
                ({ω' : Ω | (i : WithTop ℝ≥0) < τ k ω' ∧ τ k ω' ≤ (T : WithTop ℝ≥0)}.indicator
                  (1 : Ω → ℝ) ω) ∂P := by
            rw [← integral_finset_sum_fun (Finset.range n) hterm_int]
            exact setIntegral_congr_fun hA_m fun ω _ ↦
              boundedJumpCount_sub_coe_nnreal n τ hiT.le ω
          rw [hcongr]
          have hterm_val : ∀ k ∈ Finset.range n,
              ∫ ω in A, ({ω' : Ω | (i : WithTop ℝ≥0) < τ k ω' ∧
                τ k ω' ≤ (T : WithTop ℝ≥0)}.indicator (1 : Ω → ℝ) ω) ∂P =
                P.real ({ω | (i : WithTop ℝ≥0) < τ k ω ∧
                  τ k ω ≤ (T : WithTop ℝ≥0)} ∩ A) := by
            intro k hk
            have hs_m : MeasurableSet[m]
                {ω' : Ω | (i : WithTop ℝ≥0) < τ k ω' ∧ τ k ω' ≤ (T : WithTop ℝ≥0)} :=
              (hτ k (Finset.mem_range.mp hk)).measurable'
                (measurableSet_Ioc (a := (i : WithTop ℝ≥0)) (b := (T : WithTop ℝ≥0)))
            rw [setIntegral_indicator hs_m]
            simp only [Pi.one_apply]
            rw [setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
          rw [Finset.sum_congr rfl fun k hk ↦ hterm_val k hk]
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
        have hRHS : (∫⁻ p in Set.Ioi i ×ˢ A,
            ENNReal.ofReal (r_pred p.1 p.2) ∂ℱ.predictableMeasure P T) =
            ENNReal.ofReal (∫ ω in A, (∫ u in Set.Ioc (i : ℝ) (T : ℝ), r u ω) ∂P) := by
          rw [← lintegral_indicator hs_pred,
            ℱ.lintegral_predictableMeasure P (hr_pred_meas.indicator hs_pred) T]
          have hswap1 : (∫⁻ t, ∫⁻ ω,
              (Set.Ioi i ×ˢ A).indicator (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2)) (t, ω) ∂P
              ∂TauCeti.Probability.timeMeasure T) =
              ∫⁻ t in Set.Ioi i, ∫⁻ ω in A, ENNReal.ofReal (r_pred t ω) ∂P
                ∂TauCeti.Probability.timeMeasure T := by
            rw [← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun t ↦ ?_
            by_cases ht : t ∈ Set.Ioi i
            · rw [Set.indicator_of_mem ht, ← lintegral_indicator hA_m]
              refine lintegral_congr fun ω ↦ ?_
              by_cases hω : ω ∈ A <;> simp [ht, hω]
            · rw [Set.indicator_of_notMem ht]
              have hemp_ind : ∀ ω,
                  (Set.Ioi i ×ˢ A).indicator
                    (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2)) (t, ω) = 0 := fun ω ↦ by
                have : (t, ω) ∉ Set.Ioi i ×ˢ A := fun h ↦ ht h.1
                simp [this]
              simp [hemp_ind]
          rw [hswap1]
          have hjoint : Measurable (fun q : ℝ × Ω ↦ ENNReal.ofReal (r_pred q.1.toNNReal q.2)) :=
            (hr_pred_meas.mono ℱ.predictable_le_prod le_rfl).comp
              ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
          have htime_eq : (∫⁻ t in Set.Ioi i, ∫⁻ ω in A, ENNReal.ofReal (r_pred t ω) ∂P
              ∂TauCeti.Probability.timeMeasure T) =
              ∫⁻ u in Set.Ioc (i : ℝ) (T : ℝ),
                ∫⁻ ω in A, ENNReal.ofReal (r_pred u.toNNReal ω) ∂P ∂volume := by
            simpa [Real.toNNReal_coe] using
              lintegral_timeMeasure_Ioi_eq_Ioc hjoint.lintegral_prod_right'
          rw [htime_eq, lintegral_lintegral_swap hjoint.aemeasurable]
          have hr_nonneg_Ioc : ∀ ω, ∀ u ∈ Set.Ioc (i : ℝ) (T : ℝ), 0 ≤ r u ω :=
            fun ω u hu ↦ by
              rw [← Real.coe_toNNReal u (i.coe_nonneg.trans hu.1.le), ← hr_eq]
              exact hr_nonneg u.toNNReal ω
          have hinner_ω : ∀ ω,
              (∫⁻ u in Set.Ioc (i : ℝ) (T : ℝ), ENNReal.ofReal (r_pred u.toNNReal ω) ∂volume) =
                ENNReal.ofReal (∫ u in Set.Ioc (i : ℝ) (T : ℝ), r u ω) := by
            intro ω
            have hcongr_u : (∫⁻ u in Set.Ioc (i : ℝ) (T : ℝ),
                ENNReal.ofReal (r_pred u.toNNReal ω) ∂volume) =
                ∫⁻ u in Set.Ioc (i : ℝ) (T : ℝ), ENNReal.ofReal (r u ω) ∂volume :=
              setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
                rw [hr_eq, Real.coe_toNNReal u (i.coe_nonneg.trans hu.1.le)]
            rw [hcongr_u]
            have hnonneg_u : 0 ≤ᵐ[volume.restrict (Set.Ioc (i : ℝ) (T : ℝ))] fun u ↦ r u ω :=
              ae_restrict_of_forall_mem measurableSet_Ioc (hr_nonneg_Ioc ω)
            exact (ofReal_integral_eq_lintegral_ofReal
              (hr'.integrableOn_Ioc_of_nonneg i.coe_nonneg (NNReal.coe_le_coe.mpr hiT.le) ω)
              hnonneg_u).symm
          simp_rw [hinner_ω]
          have hnonneg_ω : 0 ≤ᵐ[P.restrict A] fun ω ↦ ∫ u in Set.Ioc (i : ℝ) (T : ℝ), r u ω :=
            ae_of_all _ fun ω ↦ setIntegral_nonneg measurableSet_Ioc (hr_nonneg_Ioc ω)
          exact (ofReal_integral_eq_lintegral_ofReal
            (hr'.integrable_setIntegral_Ioc i.coe_nonneg
              (NNReal.coe_le_coe.mpr hiT.le)).integrableOn hnonneg_ω).symm
        rw [hLHS, hRHS]
        congr 1
        have hcond := hr'.condExp_sub_ae_eq i.coe_nonneg (NNReal.coe_le_coe.mpr hiT.le)
        calc ∫ ω in A, (boundedJumpCount n τ (T : ℝ) ω - boundedJumpCount n τ (i : ℝ) ω) ∂P
            = ∫ ω in A, (P[boundedJumpCount n τ (T : ℝ) -
                boundedJumpCount n τ (i : ℝ) | ℱ_ℝ (i : ℝ)]) ω ∂P :=
              (setIntegral_condExp (ℱ_ℝ.le (i : ℝ))
                (hr'.integrable_sub (i : ℝ) (T : ℝ)) hA_ℝ).symm
          _ = ∫ ω in A, (P[fun ω' ↦ ∫ u in Set.Ioc (i : ℝ) (T : ℝ), r u ω' |
                ℱ_ℝ (i : ℝ)]) ω ∂P :=
              setIntegral_congr_ae (ℱ_ℝ.le (i : ℝ) _ hA_ℝ) (hcond.mono fun ω hω _ ↦ hω)
          _ = ∫ ω in A, (∫ u in Set.Ioc (i : ℝ) (T : ℝ), r u ω) ∂P :=
              setIntegral_condExp (ℱ_ℝ.le (i : ℝ))
                (hr'.integrable_setIntegral_Ioc i.coe_nonneg (NNReal.coe_le_coe.mpr hiT.le)) hA_ℝ
  have h_univ : boundedJumpMeasure ℱ n τ P T univ =
      ((ℱ.predictableMeasure P T).withDensity
        (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2))) univ := by
    have huniv : (univ : Set (ℝ≥0 × Ω)) = ({(0 : ℝ≥0)} ×ˢ univ) ∪ (Set.Ioi 0 ×ˢ univ) := by
      ext p; simp only [mem_univ, mem_union, mem_prod, mem_singleton_iff, mem_Ioi, and_true,
        true_iff, pos_iff_ne_zero]; exact eq_or_ne p.1 0
    have hdisj : Disjoint ({(0 : ℝ≥0)} ×ˢ (univ : Set Ω)) (Set.Ioi 0 ×ˢ univ) := by
      rw [Set.disjoint_left]; intro p hp1 hp2
      have hp0 : p.1 = 0 := hp1.1
      have hlt : 0 < p.1 := hp2.1
      rw [hp0] at hlt; exact lt_irrefl _ hlt
    have h1_pred : MeasurableSet[ℱ.predictable] (Set.Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Ioi_prod MeasurableSet.univ
    rw [huniv, measure_union hdisj h1_pred, measure_union hdisj h1_pred,
      hgen _ (Or.inl ⟨univ, MeasurableSet.univ, rfl⟩),
      hgen _ (Or.inr ⟨0, univ, MeasurableSet.univ, rfl⟩)]
  exact MeasureTheory.ext_of_generate_finite (predictableGenSet ℱ) rfl
    (isPiSystem_predictableGenSet ℱ) hgen h_univ

/-- **Predictable compensator expectation identity**: for every bounded strongly predictable
process `H : ℝ≥0 → Ω → ℝ`, the expected jump sum over `(0, T]` equals the expected integral
against the stochastic intensity `r`. -/
theorem integral_orderlyJumpSum_eq_integral_intensity {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 m} {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hτ : ∀ k < n, IsStoppingTime ℱ (τ k)) {r : ℝ → Ω → ℝ}
    (hr : IsStochasticIntensity
      ⟨fun t ↦ ℱ t.toNNReal, fun _ _ h ↦ ℱ.mono (Real.toNNReal_mono h), fun _ ↦ ℱ.le _⟩
      P (boundedJumpCount n τ) r)
    {r_pred : ℝ≥0 → Ω → ℝ} (hr_pred : IsStronglyPredictable ℱ r_pred)
    (hr_eq : ∀ (t : ℝ≥0) (ω : Ω), r_pred t ω = r (t : ℝ) ω)
    (hr_nonneg : ∀ (t : ℝ≥0) (ω : Ω), 0 ≤ r_pred t ω)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    (hH_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (ω : Ω), |H t ω| ≤ C) (T : ℝ≥0) :
    ∫ ω, (∑ k ∈ Finset.range n,
      if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0) ω else 0) ∂P =
      ∫ ω, (∫ t in Set.Ioc 0 (T : ℝ), H t.toNNReal ω * r t ω) ∂P := by
  obtain ⟨C, hC⟩ := hH_bdd
  have hdens := boundedJumpMeasure_eq_withDensity_predictableMeasure hτ hr hr_pred hr_eq hr_nonneg T
  have hr_pred_meas :
      Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (r_pred p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hr_pred.measurable
  have hHr_sm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 * r_pred p.1 p.2) :=
    hH.mul hr_pred
  have hHr_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 * r_pred p.1 p.2)
      ((TauCeti.Probability.timeMeasure T).prod P) := by
    refine ⟨(hHr_sm.mono ℱ.predictable_le_prod).aestronglyMeasurable, ?_⟩
    have hle : ∀ p : ℝ≥0 × Ω,
        ‖H p.1 p.2 * r_pred p.1 p.2‖ₑ ≤
          ENNReal.ofReal (max C 0) * ENNReal.ofReal (r_pred p.1 p.2) := by
      intro p
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hr_nonneg p.1 p.2),
        ← ENNReal.ofReal_mul (le_max_right C 0)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((hC p.1 p.2).trans (le_max_left C 0)) (hr_nonneg p.1 p.2))
    calc ∫⁻ p, ‖H p.1 p.2 * r_pred p.1 p.2‖ₑ ∂((TauCeti.Probability.timeMeasure T).prod P)
        ≤ ∫⁻ p, ENNReal.ofReal (max C 0) * ENNReal.ofReal (r_pred p.1 p.2)
            ∂((TauCeti.Probability.timeMeasure T).prod P) := lintegral_mono hle
      _ = ENNReal.ofReal (max C 0) *
            ∫⁻ p, ENNReal.ofReal (r_pred p.1 p.2) ∂((TauCeti.Probability.timeMeasure T).prod P) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hr_pred.measurable.mono
            ℱ.predictable_le_prod le_rfl))
      _ = ENNReal.ofReal (max C 0) *
            ∫⁻ p, ENNReal.ofReal (r_pred p.1 p.2) ∂(ℱ.predictableMeasure P T) := by
          rw [ℱ.predictableMeasure_def, lintegral_trim ℱ.predictable_le_prod hr_pred_meas]
      _ < ∞ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens]
          exact measure_lt_top _ _
  calc ∫ ω, (∑ k ∈ Finset.range n,
          if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0) ω else 0) ∂P
      = ∫ p, H p.1 p.2 ∂boundedJumpMeasure ℱ n τ P T :=
        (integral_boundedJumpMeasure_eq hτ hH (⟨C, fun p ↦ hC p.1 p.2⟩) T).symm
    _ = ∫ p, H p.1 p.2 ∂((ℱ.predictableMeasure P T).withDensity
          (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2))) := by rw [hdens]
    _ = ∫ p, (ENNReal.ofReal (r_pred p.1 p.2)).toReal • H p.1 p.2 ∂(ℱ.predictableMeasure P T) :=
        @integral_withDensity_eq_integral_toReal_smul (ℝ≥0 × Ω) ℝ ℱ.predictable
          (ℱ.predictableMeasure P T) _ _ (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2))
          hr_pred_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun p ↦ H p.1 p.2)
    _ = ∫ p, (H p.1 p.2 * r_pred p.1 p.2) ∂(ℱ.predictableMeasure P T) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hr_nonneg p.1 p.2), mul_comm]
    _ = ∫ p, (H p.1 p.2 * r_pred p.1 p.2) ∂((TauCeti.Probability.timeMeasure T).prod P) :=
        ℱ.integral_predictableMeasure P hHr_sm T
    _ = ∫ ω, (∫ t, H t ω * r_pred t ω ∂TauCeti.Probability.timeMeasure T) ∂P :=
        integral_prod_symm _ hHr_int
    _ = ∫ ω, (∫ t in Set.Ioc 0 (T : ℝ), H t.toNNReal ω * r t ω) ∂P := by
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        have hmeas_g : Measurable (fun u : ℝ ↦ H u.toNNReal ω * r_pred u.toNNReal ω) :=
          ((hH.measurable.mono ℱ.predictable_le_prod le_rfl).comp
            (measurable_real_toNNReal.prodMk measurable_const)).mul
            ((hr_pred.measurable.mono ℱ.predictable_le_prod le_rfl).comp
              (measurable_real_toNNReal.prodMk measurable_const))
        have htm := integral_timeMeasure_eq_setIntegral_Ioc hmeas_g T
        simp only [Real.toNNReal_coe] at htm
        dsimp only
        rw [htm]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [hr_eq, Real.coe_toNNReal u hu.1.le]

end DensityAndIdentity

section Witness

@[instance_reducible]
private def expJumpSigma (t : ℝ≥0) : MeasurableSpace ℝ≥0 :=
  MeasurableSpace.comap
    (fun e : ℝ≥0 ↦ if 0 < e ∧ e ≤ t then (e : WithTop ℝ≥0) else ⊤) inferInstance

private lemma expJumpSigma_le (t : ℝ≥0) :
    expJumpSigma t ≤ (inferInstance : MeasurableSpace ℝ≥0) :=
  @Measurable.comap_le ℝ≥0 (WithTop ℝ≥0) inferInstance inferInstance _
    (Measurable.ite ((measurableSet_Ioi (a := (0 : ℝ≥0))).inter (measurableSet_Iic (a := t)))
      WithTop.measurable_coe measurable_const)

private lemma expJumpSigma_mono {s t : ℝ≥0} (hst : s ≤ t) :
    expJumpSigma s ≤ expJumpSigma t := by
  let g : WithTop ℝ≥0 → WithTop ℝ≥0 := fun x ↦ if x ≤ (s : WithTop ℝ≥0) then x else ⊤
  rw [expJumpSigma, expJumpSigma, show (fun e : ℝ≥0 ↦
      if 0 < e ∧ e ≤ s then (e : WithTop ℝ≥0) else ⊤) =
      g ∘ (fun e : ℝ≥0 ↦ if 0 < e ∧ e ≤ t then (e : WithTop ℝ≥0) else ⊤) from by
    ext e; dsimp only [Function.comp_apply, g]
    by_cases hs : 0 < e ∧ e ≤ s
    · have ht : 0 < e ∧ e ≤ t := ⟨hs.1, hs.2.trans hst⟩
      rw [ite_eq_left_iff.mpr (absurd hs), ite_eq_left_iff.mpr (absurd ht),
        ite_eq_left_iff.mpr (absurd (WithTop.coe_le_coe.mpr hs.2))]
    · by_cases ht : 0 < e ∧ e ≤ t
      · have hgt : ¬ (e ≤ s) := fun h ↦ hs ⟨ht.1, h⟩
        rw [ite_eq_right_iff.mpr (absurd · hs), ite_eq_left_iff.mpr (absurd ht),
          ite_eq_right_iff.mpr (absurd · (mt WithTop.coe_le_coe.mp hgt))]
      · rw [ite_eq_right_iff.mpr (absurd · hs), ite_eq_right_iff.mpr (absurd · ht),
          ite_eq_right_iff.mpr (absurd · (not_le.mpr (WithTop.coe_lt_top s)))],
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_id.ite measurableSet_Iic measurable_const).comap_le

private def expJumpFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ≥0) where
  seq := expJumpSigma
  mono' _ _ h := expJumpSigma_mono h
  le' := expJumpSigma_le

private lemma expJump_martingale_increment (u v : ℝ≥0) (huv : u ≤ v) {V : Set ℝ≥0}
    (hV : MeasurableSet[expJumpSigma u] V) :
    ∫ e in V, ((if 0 < e ∧ e ≤ v then (1 : ℝ) else 0) - min (e : ℝ) (v : ℝ))
      ∂(TauCeti.Probability.nnrealExpMeasure 1) =
    ∫ e in V, ((if 0 < e ∧ e ≤ u then (1 : ℝ) else 0) - min (e : ℝ) (u : ℝ))
      ∂(TauCeti.Probability.nnrealExpMeasure 1) := by
  let expM := TauCeti.Probability.nnrealExpMeasure 1
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let φ : ℝ≥0 → ℝ≥0 → ℝ := fun c e ↦
    (if 0 < e ∧ e ≤ c then (1 : ℝ) else 0) - min (e : ℝ) (c : ℝ)
  let Δ : ℝ≥0 → ℝ := fun e ↦ φ v e - φ u e
  have hφ_int : ∀ c : ℝ≥0, Integrable (φ c) expM := fun c ↦ Integrable.of_bound
    ((Measurable.ite ((measurableSet_Ioi (a := (0 : ℝ≥0))).inter (measurableSet_Iic (a := c)))
      measurable_const measurable_const).sub
      (NNReal.continuous_coe.measurable.min measurable_const)).aestronglyMeasurable
    (1 + (c : ℝ)) (.of_forall fun e ↦ by
      rw [Real.norm_eq_abs]; dsimp only [φ]
      have h1 : |(if 0 < e ∧ e ≤ c then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |min (e : ℝ) (c : ℝ)| ≤ (c : ℝ) :=
        abs_le.mpr ⟨by linarith [le_min e.coe_nonneg c.coe_nonneg, c.coe_nonneg], min_le_right _ _⟩
      linarith [abs_sub (if 0 < e ∧ e ≤ c then (1 : ℝ) else 0) (min (e : ℝ) (c : ℝ))])
  have hΔ_supp : ∀ e : ℝ≥0, ¬ (u < e) → Δ e = 0 := fun e hne ↦ by
    dsimp only [Δ, φ]; by_cases he0 : e = 0
    · subst he0; simp
    have heu : e ≤ u := not_lt.mp hne
    have hev : e ≤ v := heu.trans huv
    have hcu : (e : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.mpr heu
    have hcv : (e : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hev
    simp [pos_iff_ne_zero.mpr he0, heu, hev, hcu, hcv]
  let f : ℝ → ℝ := fun x ↦
    Real.exp (-x) * (if (u : ℝ) < x then if x ≤ (v : ℝ) then
      (1 : ℝ) - (x - (u : ℝ)) else -((v : ℝ) - (u : ℝ)) else 0)
  have hΔ_Ioi : ∫ e in Set.Ioi u, Δ e ∂expM = 0 := by
    have hmap : ∫ e in Set.Ioi u, Δ e ∂expM = ∫ x,
        (if (u : ℝ) < x then if x ≤ (v : ℝ) then
          (1 : ℝ) - (x - (u : ℝ)) else -((v : ℝ) - (u : ℝ)) else 0) ∂(expMeasure 1) := by
      dsimp only [expM]
      rw [← integral_indicator measurableSet_Ioi, TauCeti.Probability.nnrealExpMeasure_def,
        integral_map measurable_real_toNNReal.aemeasurable
          (TauCeti.Probability.nnrealExpMeasure_def 1 ▸
            (((hφ_int v).sub (hφ_int u)).indicator measurableSet_Ioi).aestronglyMeasurable)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
      by_cases hux : (u : ℝ) < x
      · have hx0 : 0 ≤ x := u.coe_nonneg.trans hux.le
        have hmem : x.toNNReal ∈ Set.Ioi u := by
          rw [Set.mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx0]; exact hux
        rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (absurd hux)]
        dsimp only [Δ, φ]
        have hpos_x : 0 < x.toNNReal := Real.toNNReal_pos.mpr (u.coe_nonneg.trans_lt hux)
        have hnu : ¬ (x.toNNReal ≤ u) := not_le.mpr hmem
        have hm_u : min (x.toNNReal : ℝ) (u : ℝ) = (u : ℝ) := by
          rw [Real.coe_toNNReal x hx0, min_eq_right hux.le]
        by_cases hxv : x ≤ (v : ℝ)
        · have hxv' : x.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.mpr hxv
          have hm_v : min (x.toNNReal : ℝ) (v : ℝ) = x := by
            rw [Real.coe_toNNReal x hx0, min_eq_left hxv]
          simp only [hpos_x, hxv', hnu, hm_u, hm_v, ↓reduceIte, true_and, hxv]; ring
        · have hxv' : ¬ (x.toNNReal ≤ v) := by
            rw [Real.toNNReal_le_iff_le_coe]; exact hxv
          have hm_v : min (x.toNNReal : ℝ) (v : ℝ) = (v : ℝ) := by
            rw [Real.coe_toNNReal x hx0, min_eq_right (not_le.mp hxv).le]
          simp only [hpos_x, hxv', hnu, hm_u, hm_v, ↓reduceIte, true_and, hxv]; ring
      · have hnmem : x.toNNReal ∉ Set.Ioi u := by
          rw [Set.mem_Ioi, ← NNReal.coe_lt_coe]
          rcases le_total 0 x with hx0 | hx0
          · rwa [Real.coe_toNNReal x hx0]
          · rw [Real.toNNReal_of_nonpos hx0, NNReal.coe_zero]
            exact not_lt.mpr u.coe_nonneg
        rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr (absurd · hux)]
    rw [hmap, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    simp only [one_mul, smul_eq_mul]
    have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
      ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const (1 + ((v : ℝ) - (u : ℝ)))).mono'
        ((Real.continuous_exp.comp continuous_neg).measurable.mul
          (Measurable.ite measurableSet_Ioi
            (Measurable.ite measurableSet_Iic
              (measurable_const.sub (measurable_id.sub measurable_const)) measurable_const)
            measurable_const)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; dsimp only [f]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have huv_r : (u : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr huv
          split_ifs with h1 h2
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
          · rw [abs_zero]; linarith)
    have huv_r : (u : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr huv
    have hsplit : (∫ x in Set.Ioi (0 : ℝ), f x) =
        (∫ x in Set.Ioc (u : ℝ) (v : ℝ), Real.exp (-x) * ((1 : ℝ) - (x - (u : ℝ)))) +
        (∫ x in Set.Ioi (v : ℝ), Real.exp (-x) * (-((v : ℝ) - (u : ℝ)))) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi u.coe_nonneg,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf_int.mono_set Set.Ioc_subset_Ioi_self)
          (hf_int.mono_set (Set.Ioi_subset_Ioi u.coe_nonneg)),
        setIntegral_eq_zero_of_forall_eq_zero (fun _ hx ↦ by simp [f, not_lt.mpr hx.2]),
        zero_add, ← Set.Ioc_union_Ioi_eq_Ioi huv_r,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf_int.mono_set ((Set.Ioc_subset_Ioc_left u.coe_nonneg).trans Set.Ioc_subset_Ioi_self))
          (hf_int.mono_set (Set.Ioi_subset_Ioi (u.coe_nonneg.trans huv_r)))]
      exact congrArg₂ (· + ·)
        (setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦ by simp [f, hx.1, hx.2])
        (setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ by
          simp [f, huv_r.trans_lt hx, not_le.mpr hx])
    have h_uv : ∫ x in (u : ℝ)..(v : ℝ), Real.exp (-x) * (1 - (x - (u : ℝ))) =
        ((v : ℝ) - (u : ℝ)) * Real.exp (-(v : ℝ)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((hasDerivAt_id x).sub (hasDerivAt_const x (u : ℝ))).mul
          (hasDerivAt_neg x).exp).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring) :
          ∀ x ∈ Set.uIcc (u : ℝ) (v : ℝ),
            HasDerivAt (fun t ↦ (t - (u : ℝ)) * Real.exp (-t))
              (Real.exp (-x) * (1 - (x - (u : ℝ)))) x)
        (((Real.continuous_exp.comp continuous_neg).mul
          (continuous_const.sub (continuous_id.sub
            continuous_const))).continuousOn.intervalIntegrable)]
      simp
    have h_vi : ∫ x in Set.Ioi (v : ℝ), Real.exp (-x) * (-((v : ℝ) - (u : ℝ))) =
        -((v : ℝ) - (u : ℝ)) * Real.exp (-(v : ℝ)) := by
      rw [integral_mul_const, integral_exp_neg_Ioi (v : ℝ)]; ring
    change (∫ x in Set.Ioi (0 : ℝ), f x) = 0
    rw [hsplit, ← intervalIntegral.integral_of_le huv_r, h_uv, h_vi]; ring
  rw [← sub_eq_zero, ← integral_sub (hφ_int v).integrableOn (hφ_int u).integrableOn,
    ← integral_indicator (expJumpSigma_le u V hV)]
  obtain ⟨S, _, rfl⟩ := hV
  let pre := (fun e : ℝ≥0 ↦ if 0 < e ∧ e ≤ u then (e : WithTop ℝ≥0) else ⊤) ⁻¹' S
  by_cases htop : (⊤ : WithTop ℝ≥0) ∈ S
  · rw [← integral_indicator measurableSet_Ioi] at hΔ_Ioi
    rwa [show pre.indicator Δ = (Set.Ioi u).indicator Δ from funext fun e ↦ by
      by_cases he : u < e
      · have hmem : e ∈ pre := by
          rw [Set.mem_preimage, ite_eq_right_iff.mpr fun ⟨_, hle⟩ ↦ absurd hle (not_le.mpr he)]
          exact htop
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem he]
      · by_cases heV : e ∈ pre
        · rw [Set.indicator_of_mem heV, Set.indicator_of_notMem he, hΔ_supp e he]
        · rw [Set.indicator_of_notMem heV, Set.indicator_of_notMem he]]
  · refine integral_eq_zero_of_ae (.of_forall fun e ↦ ?_)
    by_cases heV : e ∈ pre
    · rw [Set.indicator_of_mem heV]
      exact hΔ_supp e fun hgt ↦ htop (by
        rwa [Set.mem_preimage, ite_eq_right_iff.mpr fun ⟨_, hle⟩ ↦ absurd hle (not_le.mpr hgt)]
          at heV)
    · rw [Set.indicator_of_notMem heV]; rfl

/-- Non-vacuity witness on `ℝ≥0` equipped with the unit-rate exponential law `nnrealExpMeasure 1`,
verifying all hypotheses and conclusions of `boundedJumpMeasure_eq_withDensity_predictableMeasure`
and `integral_orderlyJumpSum_eq_integral_intensity` with strictly positive jump mass and
compensator expectation. -/
theorem exists_nontrivial_boundedJumpMeasure_witness :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 m) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (n : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0)
      (r : ℝ → Ω → ℝ) (r_pred H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0),
      0 < n ∧ 0 < T ∧
      (∀ k < n, IsStoppingTime ℱ (τ k)) ∧
      (∀ k < n, ∀ ω, 0 < τ k ω) ∧
      IsStochasticIntensity
        ⟨fun t ↦ ℱ t.toNNReal, fun _ _ h ↦ ℱ.mono (Real.toNNReal_mono h), fun _ ↦ ℱ.le _⟩
        P (boundedJumpCount n τ) r ∧
      IsStronglyPredictable ℱ r_pred ∧
      (∀ (t : ℝ≥0) (ω : Ω), r_pred t ω = r (t : ℝ) ω) ∧
      (∀ (t : ℝ≥0) (ω : Ω), 0 ≤ r_pred t ω) ∧
      IsStronglyPredictable ℱ H ∧
      (∃ C : ℝ, ∀ (t : ℝ≥0) (ω : Ω), |H t ω| ≤ C) ∧
      boundedJumpMeasure ℱ n τ P T =
        (ℱ.predictableMeasure P T).withDensity (fun p ↦ ENNReal.ofReal (r_pred p.1 p.2)) ∧
      ∫ ω, (∑ k ∈ Finset.range n,
        if 0 < τ k ω ∧ τ k ω ≤ (T : WithTop ℝ≥0) then H ((τ k ω).untopD 0) ω else 0) ∂P =
        ∫ ω, (∫ t in Set.Ioc 0 (T : ℝ), H t.toNNReal ω * r t ω) ∂P ∧
      0 < (boundedJumpMeasure ℱ n τ P T).real Set.univ ∧
      0 < ∫ ω, (∫ t in Set.Ioc 0 (T : ℝ), H t.toNNReal ω * r t ω) ∂P := by
  let ℱ := expJumpFiltration
  let P : Measure ℝ≥0 := TauCeti.Probability.nnrealExpMeasure 1
  have hP : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let τ : ℕ → ℝ≥0 → WithTop ℝ≥0 := fun _ ω ↦ if ω = 0 then ⊤ else (ω : WithTop ℝ≥0)
  let r_pred : ℝ≥0 → ℝ≥0 → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ 0 ω then (1 : ℝ) else 0
  let r : ℝ → ℝ≥0 → ℝ := fun t ω ↦ r_pred t.toNNReal ω
  let H : ℝ≥0 → ℝ≥0 → ℝ := fun t _ ↦ min (t : ℝ) 1 + 1
  have hτ_pos : ∀ k < 1, ∀ ω, 0 < τ k ω := fun _ _ ω ↦ by
    dsimp only [τ]; split_ifs with hω
    · exact WithTop.coe_lt_top 0
    · exact WithTop.coe_lt_coe.mpr (pos_iff_ne_zero.mpr hω)
  have hτ_le_iff : ∀ k (t : ℝ≥0) (ω : ℝ≥0),
      τ k ω ≤ (t : WithTop ℝ≥0) ↔ 0 < ω ∧ ω ≤ t := fun k t ω ↦ by
    dsimp only [τ]; split_ifs with hω
    · subst hω; exact iff_of_false (not_le.mpr (WithTop.coe_lt_top t)) (fun h ↦ lt_irrefl _ h.1)
    · rw [WithTop.coe_le_coe]; simp [pos_iff_ne_zero.mpr hω]
  have hτ_st : ∀ k < 1, IsStoppingTime ℱ (τ k) := fun k _ t ↦ by
    have hpre : {ω : ℝ≥0 | τ k ω ≤ (t : WithTop ℝ≥0)} =
        (fun e : ℝ≥0 ↦ if 0 < e ∧ e ≤ t then (e : WithTop ℝ≥0) else ⊤) ⁻¹'
          Set.Iic (t : WithTop ℝ≥0) := by
      ext ω
      rw [Set.mem_ofPred_eq, hτ_le_iff k t ω, Set.mem_preimage, Set.mem_Iic]
      split_ifs with h
      · exact iff_of_true h (WithTop.coe_le_coe.mpr h.2)
      · exact iff_of_false h (not_le.mpr (WithTop.coe_lt_top t))
    rw [hpre]
    exact measurableSet_Iic.preimage (@comap_measurable ℝ≥0 (WithTop ℝ≥0) inferInstance _)
  have hr_pred_nonneg : ∀ (t : ℝ≥0) (ω : ℝ≥0), 0 ≤ r_pred t ω := fun _ _ ↦ by
    dsimp only [r_pred]; split_ifs <;> norm_num
  have hr_pred : IsStronglyPredictable ℱ r_pred := by
    have hadap : StronglyAdapted ℱ r_pred := fun t ↦ by
      have hset : {ω : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ 0 ω} =
          ((fun e : ℝ≥0 ↦ if 0 < e ∧ e ≤ t then (e : WithTop ℝ≥0) else ⊤) ⁻¹'
            Set.Iio (t : WithTop ℝ≥0))ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio]
        by_cases hω : ω = 0
        · subst hω
          dsimp only [τ]
          rw [ite_eq_left_iff.mpr (absurd rfl)]
          split_ifs with h
          · exact False.elim (lt_irrefl _ h.1)
          · exact iff_of_true le_top (not_lt.mpr le_top)
        · have hpos : 0 < ω := pos_iff_ne_zero.mpr hω
          have htau : τ 0 ω = (ω : WithTop ℝ≥0) := ite_eq_right_iff.mpr (absurd · hω)
          rw [htau, WithTop.coe_le_coe]
          split_ifs with h
          · rw [WithTop.coe_lt_coe]; exact not_lt.symm
          · have htω : t ≤ ω := by
              by_contra hlt; exact h ⟨hpos, (not_le.mp hlt).le⟩
            exact iff_of_true htω (not_lt.mpr le_top)
      have hm_set : MeasurableSet[ℱ t] {ω : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ 0 ω} := by
        rw [hset]
        exact (measurableSet_Iio.preimage
          (@comap_measurable ℝ≥0 (WithTop ℝ≥0) inferInstance _)).compl
      have heq : r_pred t = {ω : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ 0 ω}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; dsimp only [r_pred]
        by_cases h : (t : WithTop ℝ≥0) ≤ τ 0 ω
        · rw [ite_eq_left_iff.mpr (absurd h), Set.indicator_of_mem h]
        · rw [ite_eq_right_iff.mpr (absurd · h), Set.indicator_of_notMem h]
      rw [heq]
      exact (@measurable_const ℝ ℝ≥0 _ (ℱ t) 1).indicator hm_set |>.stronglyMeasurable
    refine hadap.isStronglyPredictable_of_isLeftContinuous fun ω t ↦ ?_
    by_cases hω : ω = 0
    · subst hω
      have hconst : (fun s : ℝ≥0 ↦ r_pred s 0) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
        dsimp only [r_pred, τ]; simp only [↓reduceIte, le_top]
      rw [hconst]
      exact continuousWithinAt_const
    · have htau : τ 0 ω = (ω : WithTop ℝ≥0) := ite_eq_right_iff.mpr (absurd · hω)
      rcases le_or_gt t ω with htω | hωt
      · have hsub : ∀ s ∈ Set.Iio t, r_pred s ω = r_pred t ω := fun s hs ↦ by
          have h1 : (s : WithTop ℝ≥0) ≤ τ 0 ω :=
            htau ▸ WithTop.coe_le_coe.mpr (hs.le.trans htω)
          have h2 : (t : WithTop ℝ≥0) ≤ τ 0 ω := htau ▸ WithTop.coe_le_coe.mpr htω
          dsimp only [r_pred]
          rw [ite_eq_left_iff.mpr (absurd h1), ite_eq_left_iff.mpr (absurd h2)]
        exact continuousWithinAt_const.congr hsub rfl
      · have hnhds : ∀ᶠ s in 𝓝 t, r_pred s ω = r_pred t ω := by
          filter_upwards [isOpen_Ioi.mem_nhds hωt] with s hs
          have h1 : ¬ ((s : WithTop ℝ≥0) ≤ τ 0 ω) := by
            rw [htau, WithTop.coe_le_coe]; exact not_le.mpr hs
          have h2 : ¬ ((t : WithTop ℝ≥0) ≤ τ 0 ω) := by
            rw [htau, WithTop.coe_le_coe]; exact not_le.mpr hωt
          dsimp only [r_pred]
          rw [ite_eq_right_iff.mpr (absurd · h1), ite_eq_right_iff.mpr (absurd · h2)]
        exact (continuousAt_const.congr (hnhds.mono fun _ hs ↦ hs.symm)).continuousWithinAt
  let ℱ_ℝ : Filtration ℝ (inferInstance : MeasurableSpace ℝ≥0) :=
    ⟨fun t ↦ ℱ t.toNNReal, fun _ _ h ↦ ℱ.mono (Real.toNNReal_mono h), fun _ ↦ ℱ.le _⟩
  let N := boundedJumpCount 1 τ
  have hr_int_Ioc : ∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Set.Ioc 0 t) := fun t _ ω ↦ by
    have hmeas : Measurable (fun s : ℝ ↦ r s ω) := by
      dsimp only [r, r_pred]
      exact measurable_const.ite
        (measurableSet_Iic.preimage
          (WithTop.continuous_coe.measurable.comp measurable_real_toNNReal))
        measurable_const
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable 1
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [r, r_pred]; split_ifs <;> norm_num
  have hI_val : ∀ t : ℝ, 0 ≤ t → ∀ ω : ℝ≥0,
      integratedIntensity r t ω = if ω = 0 then t else min (ω : ℝ) t := fun t ht ω ↦ by
    rw [integratedIntensity_apply]
    by_cases hω : ω = 0
    · subst hω
      have hcongr : Set.EqOn (fun s ↦ r s 0) (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 t) := fun s _ ↦ by
        dsimp only [r, r_pred, τ]; simp only [↓reduceIte, le_top]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le ht, sub_zero, mul_one, ite_eq_left_iff.mpr (absurd rfl)]
    · have htau : τ 0 ω = (ω : WithTop ℝ≥0) := ite_eq_right_iff.mpr (absurd · hω)
      rw [ite_eq_right_iff.mpr (absurd · hω)]
      let m := min (ω : ℝ) t
      have hm0 : 0 ≤ m := le_min ω.coe_nonneg ht
      have hmt : m ≤ t := min_le_right _ _
      have hmω : m ≤ (ω : ℝ) := min_le_left _ _
      rw [← Set.Ioc_union_Ioc_eq_Ioc hm0 hmt, setIntegral_union
        (Set.Ioc_disjoint_Ioi_same.mono_right Set.Ioc_subset_Ioi_self) measurableSet_Ioc
        ((hr_int_Ioc t ht ω).mono_set (Set.Ioc_subset_Ioc_right hmt))
        ((hr_int_Ioc t ht ω).mono_set (Set.Ioc_subset_Ioc_left hm0))]
      have h1 : ∫ s in Set.Ioc 0 m, r s ω = m := by
        have hcongr : Set.EqOn (fun s ↦ r s ω) (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 m) := fun s hs ↦ by
          simp only [r, r_pred, htau, WithTop.coe_le_coe]
          exact ite_eq_left_iff.mpr fun h ↦
            absurd (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hmω)) h
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le hm0, sub_zero, mul_one]
      have h2 : ∫ s in Set.Ioc m t, r s ω = 0 := by
        rcases le_or_gt t (ω : ℝ) with htω | hωt
        · have hm_eq : m = t := min_eq_right htω
          simp [hm_eq]
        · have hm_eq : m = (ω : ℝ) := min_eq_left hωt.le
          have hcongr : Set.EqOn (fun s ↦ r s ω) (fun _ ↦ (0 : ℝ)) (Set.Ioc m t) := fun s hs ↦ by
            simp only [r, r_pred, htau, WithTop.coe_le_coe]
            have hgt : ¬ (s.toNNReal ≤ ω) := by
              rw [Real.toNNReal_le_iff_le_coe]; exact not_le.mpr (hm_eq ▸ hs.1)
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt
          rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
      rw [h1, h2, add_zero]
  have hI_adap : Adapted ℱ_ℝ (integratedIntensity r) := fun t ↦ by
    by_cases ht : 0 ≤ t
    · let ψ : WithTop ℝ≥0 → ℝ := fun x ↦ if x = ⊤ then t else ((x.untopD 0 : ℝ≥0) : ℝ)
      have heq : integratedIntensity r t = ψ ∘
          (fun e : ℝ≥0 ↦ if 0 < e ∧ e ≤ t.toNNReal then (e : WithTop ℝ≥0) else ⊤) := by
        ext ω; rw [Function.comp_apply, hI_val t ht ω]
        by_cases hω : ω = 0
        · subst hω; simp [ψ]
        · have hpos : 0 < ω := pos_iff_ne_zero.mpr hω
          rw [ite_eq_right_iff.mpr (absurd · hω)]
          by_cases hωt : ω ≤ t.toNNReal
          · have hωt' : (ω : ℝ) ≤ t := by
              simpa [Real.coe_toNNReal t ht] using NNReal.coe_le_coe.mpr hωt
            rw [min_eq_left hωt', ite_eq_left_iff.mpr (absurd ⟨hpos, hωt⟩)]
            dsimp only [ψ]
            rw [ite_eq_right_iff.mpr (absurd · WithTop.coe_ne_top), WithTop.untopD_coe]
          · have htω : t < (ω : ℝ) := by
              have := not_le.mp hωt
              simpa [Real.coe_toNNReal t ht] using NNReal.coe_lt_coe.mpr this
            simp [hωt, ψ, min_eq_right htω.le]
      rw [heq]
      have hψ : Measurable ψ := Measurable.ite (measurableSet_singleton ⊤) measurable_const
        (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0))
      exact hψ.comp (@comap_measurable ℝ≥0 (WithTop ℝ≥0) inferInstance _)
    · have h0 : integratedIntensity r t = fun _ ↦ (0 : ℝ) := funext fun ω ↦
        integratedIntensity_eq_zero_of_nonpos r (not_le.mp ht).le ω
      rw [h0]
      exact measurable_const
  have hI_int : ∀ t : ℝ, Integrable (integratedIntensity r t) P := fun t ↦ by
    refine Integrable.of_bound
      ((hI_adap t).mono (ℱ_ℝ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable (max t 0)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases ht : 0 ≤ t
    · rw [hI_val t ht ω]
      split_ifs
      · rw [abs_of_nonneg ht]; exact le_max_left t 0
      · rw [abs_of_nonneg (le_min ω.coe_nonneg ht)]
        exact (min_le_right _ _).trans (le_max_left t 0)
    · rw [integratedIntensity_eq_zero_of_nonpos r (not_le.mp ht).le ω, abs_zero]
      exact le_max_right t 0
  have hN_adap : Adapted ℱ_ℝ N := fun t ↦ by
    by_cases ht : 0 ≤ t
    · have heq : N t = {ω | τ 0 ω ≤ (t.toNNReal : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp only [N, boundedJumpCount_apply, Finset.sum_range_one, ht, true_and]
        by_cases h : τ 0 ω ≤ (t.toNNReal : WithTop ℝ≥0)
        · rw [ite_eq_left_iff.mpr (absurd h), Set.indicator_of_mem h]
        · rw [ite_eq_right_iff.mpr (absurd · h), Set.indicator_of_notMem h]
      rw [heq]
      exact (@measurable_const ℝ ℝ≥0 _ (ℱ_ℝ t) 1).indicator (hτ_st 0 zero_lt_one t.toNNReal)
    · have h0 : N t = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        simp [N, boundedJumpCount_apply, ht]
      rw [h0]
      exact measurable_const
  have hM_int : ∀ t : ℝ, Integrable (compensatedCount N r t) P := fun t ↦ by
    refine (Integrable.of_bound
      ((hN_adap t).mono (ℱ_ℝ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)).sub (hI_int t)
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedJumpCount_nonneg _ _ _ _)]
    simpa using boundedJumpCount_le 1 τ t ω
  have hae_pos : ∀ᵐ ω : ℝ≥0 ∂P, 0 < ω := by
    rw [show P = (expMeasure 1).map Real.toNNReal from TauCeti.Probability.nnrealExpMeasure_def 1,
      ae_map_iff measurable_real_toNNReal.aemeasurable (measurableSet_Ioi (a := (0 : ℝ≥0)))]
    exact (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ Real.toNNReal_pos.mpr h
  have hM_mart : Martingale (compensatedCount N r) ℱ_ℝ P := by
    have hM_adap : StronglyAdapted ℱ_ℝ (compensatedCount N r) := fun t ↦
      ((hN_adap t).sub (hI_adap t)).stronglyMeasurable
    refine ⟨hM_adap, fun s t hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ_ℝ.le s) (hM_int t)
      (fun _ _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_)
      (hM_adap s).aestronglyMeasurable).symm
    let g : ℝ≥0 → ℝ≥0 → ℝ := fun c e ↦
      (if 0 < e ∧ e ≤ c then (1 : ℝ) else 0) - min (e : ℝ) (c : ℝ)
    have hM_ae : ∀ u : ℝ, (fun ω ↦ N u ω - integratedIntensity r u ω) =ᵐ[P]
        fun e : ℝ≥0 ↦ g u.toNNReal e := fun u ↦ by
      filter_upwards [hae_pos] with e he_pos
      by_cases hu : 0 ≤ u
      · rw [hI_val u hu e, ite_eq_right_iff.mpr (absurd · he_pos.ne')]
        simp only [N, boundedJumpCount_apply, Finset.sum_range_one, hu, true_and,
          hτ_le_iff, Real.coe_toNNReal u hu, g]
      · have hunp := (not_le.mp hu).le
        rw [integratedIntensity_eq_zero_of_nonpos r hunp]
        have hNu : N u e = 0 := by simp [N, boundedJumpCount_apply, hu]
        rw [hNu, sub_zero, Real.toNNReal_of_nonpos hunp]
        simp [g, not_le.mpr he_pos]
    have hA_m : MeasurableSet A := ℱ_ℝ.le s A hA
    change ∫ ω in A, (N s ω - integratedIntensity r s ω) ∂P =
      ∫ ω in A, (N t ω - integratedIntensity r t ω) ∂P
    rw [setIntegral_congr_ae hA_m ((hM_ae s).mono fun _ h _ ↦ h),
      setIntegral_congr_ae hA_m ((hM_ae t).mono fun _ h _ ↦ h)]
    exact (expJump_martingale_increment s.toNNReal t.toNNReal (Real.toNNReal_mono hst) hA).symm
  have hr : IsStochasticIntensity ℱ_ℝ P (boundedJumpCount 1 τ) r :=
    isStochasticIntensity_iff.mpr
      ⟨fun t _ ω ↦ hr_pred_nonneg t.toNNReal ω, hr_int_Ioc, hI_adap, hI_int, hM_mart⟩
  have hH_pred : IsStronglyPredictable ℱ H :=
    (stronglyAdapted_const' ℱ fun t ↦ min (t : ℝ) 1 + 1).isStronglyPredictable_of_continuous
      fun _ ↦ (NNReal.continuous_coe.min continuous_const).add continuous_const
  have hH_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (ω : ℝ≥0), |H t ω| ≤ C := ⟨2, fun t _ ↦ by
    dsimp only [H]
    have h1 : 0 ≤ min (t : ℝ) 1 + 1 := by linarith [le_min t.coe_nonneg (zero_le_one' ℝ)]
    have h2 : min (t : ℝ) 1 + 1 ≤ 2 := by linarith [min_le_right (t : ℝ) 1]
    rw [abs_of_nonneg h1]; exact h2⟩
  have hdens := boundedJumpMeasure_eq_withDensity_predictableMeasure hτ_st hr hr_pred
    (fun t _ ↦ by dsimp only [r]; rw [Real.toNNReal_coe]) hr_pred_nonneg 1
  have hid := integral_orderlyJumpSum_eq_integral_intensity hτ_st hr hr_pred
    (fun t _ ↦ by dsimp only [r]; rw [Real.toNNReal_coe]) hr_pred_nonneg hH_pred hH_bdd 1
  have hwin_eq : {ω : ℝ≥0 | 0 < τ 0 ω ∧ τ 0 ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)} =
      Set.Ioc (0 : ℝ≥0) 1 := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, hτ_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
      dsimp only [τ]
      rw [ite_eq_right_iff.mpr (absurd · h.1.ne')]
      exact WithTop.coe_lt_coe.mpr h.1, h⟩⟩
  have hP_Ioc : P.real (Set.Ioc (0 : ℝ≥0) 1) = 1 - Real.exp (-1) := by
    have _ := isProbabilityMeasure_expMeasure one_pos
    have hpre : Real.toNNReal ⁻¹' Set.Ioc (0 : ℝ≥0) 1 = Set.Ioc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨hx0, hx1⟩
        have hx_pos : 0 < x := by
          by_contra hxle
          rw [Real.toNNReal_of_nonpos (not_lt.mp hxle)] at hx0
          exact lt_irrefl _ hx0
        exact ⟨hx_pos, Real.toNNReal_le_iff_le_coe.mp hx1⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨Real.toNNReal_pos.mpr hx0, Real.toNNReal_le_iff_le_coe.mpr hx1⟩
    have hmeas_eq : P (Set.Ioc (0 : ℝ≥0) 1) = expMeasure 1 (Set.Ioc (0 : ℝ) 1) := by
      rw [show P = (expMeasure 1).map Real.toNNReal from TauCeti.Probability.nnrealExpMeasure_def 1,
        Measure.map_apply measurable_real_toNNReal measurableSet_Ioc, hpre]
    have hreal_eq : P.real (Set.Ioc (0 : ℝ≥0) 1) = (expMeasure 1).real (Set.Ioc (0 : ℝ) 1) := by
      simp [Measure.real, hmeas_eq]
    have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioi (0 : ℝ) \ Set.Ioi 1 := by
      ext x; simp [Set.mem_Ioc]
    have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
    have hdiff : (expMeasure 1).real (Set.Ioi (0 : ℝ) \ Set.Ioi 1) =
        (expMeasure 1).real (Set.Ioi 0) - (expMeasure 1).real (Set.Ioi 1) :=
      measureReal_sdiff hsub measurableSet_Ioi (measure_ne_top _ _)
    rw [hreal_eq, hsplit, hdiff, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 0,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 1]
    simp
  have hpos_val : (0 : ℝ) < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_zero]
  have hmass_pos : 0 < (boundedJumpMeasure ℱ 1 τ P 1).real Set.univ := by
    have huniv : (boundedJumpMeasure ℱ 1 τ P 1) Set.univ = P (Set.Ioc (0 : ℝ≥0) 1) := by
      rw [boundedJumpMeasure_apply ℱ 1 hτ_st P 1 MeasurableSet.univ, Finset.sum_range_one]
      simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, hwin_eq]
    rw [Measure.real, huniv, ← Measure.real_def, hP_Ioc]
    exact hpos_val
  have hcomp_pos : 0 < ∫ ω, (∫ t in Set.Ioc 0 ((1 : ℝ≥0) : ℝ), H t.toNNReal ω * r t ω) ∂P := by
    rw [← hid]
    have hind_val : (∫ ω, (Set.Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        1 - Real.exp (-1) := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one, hP_Ioc]
    have hle : (∫ ω, (Set.Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) ≤
        ∫ ω, (∑ k ∈ Finset.range 1,
          if 0 < τ k ω ∧ τ k ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) then
            H ((τ k ω).untopD 0) ω else 0) ∂P := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc) ?_ fun ω ↦ ?_
      · have hsm : StronglyMeasurable
            (fun ω ↦ ∑ k ∈ Finset.range 1,
              if 0 < τ k ω ∧ τ k ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) then
                H ((τ k ω).untopD 0) ω else 0) := by
          simp only [Finset.sum_range_one]
          have hmeas_H : Measurable (fun ω ↦ H ((τ 0 ω).untopD 0) ω) :=
            ((NNReal.continuous_coe.measurable.comp
              ((hτ_st 0 zero_lt_one).measurable'.untopD 0)).min measurable_const).add
              measurable_const
          exact (hmeas_H.ite ((hτ_st 0 zero_lt_one).measurable'
            (measurableSet_Ioc (a := (0 : WithTop ℝ≥0))
              (b := ((1 : ℝ≥0) : WithTop ℝ≥0)))) measurable_const).stronglyMeasurable
        refine Integrable.of_bound hsm.aestronglyMeasurable 2 (.of_forall fun ω' ↦ ?_)
        rw [Real.norm_eq_abs, Finset.sum_range_one]
        split_ifs
        · dsimp only [H]
          have h1 : 0 ≤ min (((τ 0 ω').untopD 0 : ℝ≥0) : ℝ) 1 + 1 := by
            linarith [le_min ((τ 0 ω').untopD 0).coe_nonneg (zero_le_one' ℝ)]
          have h2 : min (((τ 0 ω').untopD 0 : ℝ≥0) : ℝ) 1 + 1 ≤ 2 := by
            linarith [min_le_right (((τ 0 ω').untopD 0 : ℝ≥0) : ℝ) 1]
          rw [abs_of_nonneg h1]; exact h2
        · simp
      · rw [Finset.sum_range_one]
        by_cases hmem : ω ∈ Set.Ioc (0 : ℝ≥0) 1
        · have hwin : 0 < τ 0 ω ∧ τ 0 ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := by
            rw [← hwin_eq] at hmem; exact hmem
          rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (absurd hwin)]
          dsimp only [H]
          linarith [le_min ((τ 0 ω).untopD 0).coe_nonneg (zero_le_one' ℝ)]
        · have hnwin : ¬ (0 < τ 0 ω ∧ τ 0 ω ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)) := by
            rw [← hwin_eq] at hmem; exact hmem
          rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr (absurd · hnwin)]
    linarith [hind_val, hle]
  refine ⟨ℝ≥0, inferInstance, ℱ, P, hP, 1, τ, r, r_pred, H, 1, Nat.zero_lt_one, zero_lt_one,
    hτ_st, hτ_pos, hr, hr_pred, fun t _ ↦ by dsimp only [r]; rw [Real.toNNReal_coe], hr_pred_nonneg,
    hH_pred, hH_bdd, hdens, hid, hmass_pos, hcomp_pos⟩

end Witness

end ProbabilityTheory
