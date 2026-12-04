/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

/-!
# Weakly Measurable Multifunctions, Kuratowski–Ryll-Nardzewski Selection, and Filippov's Lemma

This module develops the theory of weakly measurable (Effros-measurable) set-valued maps,
closed-measurable set-valued maps, their distance-function characterization, an explicit Cauchy
ball-refinement proof of the Kuratowski–Ryll-Nardzewski measurable selection theorem on complete
separable metric spaces and Polish Borel spaces, the Castaing representation theorem, Carathéodory
maps and joint measurability, Filippov's implicit measurable selection lemma for compact-valued
multifunctions, and measurable graph corollaries.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

Inside `PaperLib.MeasureTheory.Selection.MeasurableMultifunction`:

* `IsWeaklyMeasurableMultifunction`: weak (open-hitting) measurability of `F : Ω → Set X`.
* `IsClosedMeasurableMultifunction`: closed-hitting measurability of `F : Ω → Set X`.
* `IsCastaingRepresentation`: countable dense sequence of measurable selectors of `F`.
* `IsCaratheodory`: maps `g : Ω → U → Y` measurable in `ω` and continuous in `u`.

## Main results

Inside `PaperLib.MeasureTheory.Selection.MeasurableMultifunction`:

* `isWeaklyMeasurableMultifunction_iff_isEffrosMeasurable`, `isWeaklyMeasurableMultifunction_const`,
  `isWeaklyMeasurableMultifunction_singleton`, `IsWeaklyMeasurableMultifunction.closure`,
  `IsWeaklyMeasurableMultifunction.iUnion`, `IsWeaklyMeasurableMultifunction.comp_measurable`,
  `IsClosedMeasurableMultifunction.isWeaklyMeasurable`: equivalence with
  `MeasureTheory.IsEffrosMeasurable`, closure properties of weak measurability, and the implication
  from closed-hitting to weak measurability in pseudo-metric spaces.
* `isWeaklyMeasurableMultifunction_iff_measurable_infDist`,
  `IsWeaklyMeasurableMultifunction.measurable_infDist`: distance-function characterization of weak
  measurability in separable metric spaces.
* `kuratowskiRyllNardzewski_cauchy_refinement`, `kuratowskiRyllNardzewski_exists_selector`:
  explicit recursive first-hitting-time Cauchy ball refinement and the Kuratowski–Ryll-Nardzewski
  measurable selection theorem.
* `IsCastaingRepresentation.isWeaklyMeasurable`, `castaingRepresentation_iff_weaklyMeasurable`:
  Castaing representation for nonempty closed-valued weakly measurable multifunctions into Polish
  Borel spaces.
* `measurable_caratheodory_comp`, `isWeaklyMeasurableMultifunction_compact_fiber`,
  `filippov_implicit_measurable_selection`: Carathéodory joint measurability and Filippov's
  implicit measurable selection lemma.
* `measurableSet_graph_of_isWeaklyMeasurable`: measurability of the graph of a closed-valued
  weakly measurable multifunction into a Polish Borel space.
* `not_exists_measurable_selection_singleton_comap_sq`: counterexample showing the singleton
  multifunction fails to admit a measurable selector under the pullback σ-algebra of `x ↦ x ^ 2`.

## References

* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Theorem 12.13, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  II, Ch. 6, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

measurable selection, weakly measurable multifunction, Kuratowski-Ryll-Nardzewski,
Castaing representation, Caratheodory map, Filippov lemma
-/

public section

namespace PaperLib.MeasureTheory.Selection.MeasurableMultifunction

open Filter Metric Set TopologicalSpace
open scoped Topology

section WeaklyAndClosedMeasurable

variable {Ω X : Type*}

/-- A multifunction `F : Ω → Set X` from a measurable space into a topological space is weakly
measurable if `{ω | (F ω ∩ U).Nonempty}` is measurable in `Ω` for every open set `U ⊆ X`. -/
def IsWeaklyMeasurableMultifunction [MeasurableSpace Ω] [TopologicalSpace X]
    (F : Ω → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → MeasurableSet {ω | (F ω ∩ U).Nonempty}

/-- Equivalence characterization of `IsWeaklyMeasurableMultifunction`. -/
@[grind =]
lemma isWeaklyMeasurableMultifunction_iff [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} :
    IsWeaklyMeasurableMultifunction F ↔
      ∀ U : Set X, IsOpen U → MeasurableSet {ω | (F ω ∩ U).Nonempty} :=
  Iff.rfl

/-- Definitional unfolding of `IsWeaklyMeasurableMultifunction`. -/
lemma isWeaklyMeasurableMultifunction_def [MeasurableSpace Ω] [TopologicalSpace X]
    (F : Ω → Set X) :
    IsWeaklyMeasurableMultifunction F =
      ∀ U : Set X, IsOpen U → MeasurableSet {ω | (F ω ∩ U).Nonempty} :=
  propext isWeaklyMeasurableMultifunction_iff

/-- Weak measurability of a multifunction is equivalent to `MeasureTheory.IsEffrosMeasurable`. -/
lemma isWeaklyMeasurableMultifunction_iff_isEffrosMeasurable
    [MeasurableSpace Ω] [TopologicalSpace X] {F : Ω → Set X} :
    IsWeaklyMeasurableMultifunction F ↔ _root_.MeasureTheory.IsEffrosMeasurable F :=
  Iff.rfl

/-- For a weakly measurable multifunction `F` and an open set `U`, the hitting set
`{ω | (F ω ∩ U).Nonempty}` is measurable. -/
@[measurability]
lemma IsWeaklyMeasurableMultifunction.measurableSet_inter [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsWeaklyMeasurableMultifunction F) {U : Set X} (hU : IsOpen U) :
    MeasurableSet {ω | (F ω ∩ U).Nonempty} :=
  hF U hU

/-- Every constant multifunction `ω ↦ S` is weakly measurable. -/
lemma isWeaklyMeasurableMultifunction_const [MeasurableSpace Ω] [TopologicalSpace X]
    (S : Set X) :
    IsWeaklyMeasurableMultifunction (fun _ : Ω ↦ S) := by
  intro U _
  by_cases h : (S ∩ U).Nonempty
  · rw [show {ω : Ω | (S ∩ U).Nonempty} = Set.univ from Set.eq_univ_of_forall fun _ ↦ h]
    exact MeasurableSet.univ
  · rw [show {ω : Ω | (S ∩ U).Nonempty} = ∅ from Set.eq_empty_of_forall_notMem fun _ ↦ h]
    exact MeasurableSet.empty

/-- If `f : Ω → X` is measurable into a space whose open sets are measurable, then the singleton
multifunction `ω ↦ {f ω}` is weakly measurable. -/
lemma isWeaklyMeasurableMultifunction_singleton [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : Ω → X} (hf : Measurable f) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ {f ω}) := by
  intro U hU
  have h_eq : {ω | ({f ω} ∩ U).Nonempty} = f ⁻¹' U := by
    ext ω
    exact Set.singleton_inter_nonempty
  rw [h_eq]
  exact hf hU.measurableSet

/-- The pointwise closure `ω ↦ closure (F ω)` of a weakly measurable multifunction is weakly
measurable. -/
theorem IsWeaklyMeasurableMultifunction.closure [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsWeaklyMeasurableMultifunction F) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ _root_.closure (F ω)) := by
  intro U hU
  have h_eq : {ω | (_root_.closure (F ω) ∩ U).Nonempty} = {ω | (F ω ∩ U).Nonempty} := by
    ext ω
    exact closure_inter_open_nonempty_iff hU
  rw [h_eq]
  exact hF U hU

/-- A countable union `ω ↦ ⋃ i, F i ω` of weakly measurable multifunctions is weakly measurable. -/
theorem IsWeaklyMeasurableMultifunction.iUnion {ι : Sort*} [Countable ι]
    [MeasurableSpace Ω] [TopologicalSpace X] {F : ι → Ω → Set X}
    (hF : ∀ i, IsWeaklyMeasurableMultifunction (F i)) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ ⋃ i, F i ω) := by
  intro U hU
  have h_eq : {ω | ((⋃ i, F i ω) ∩ U).Nonempty} = ⋃ i, {ω | (F i ω ∩ U).Nonempty} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.iUnion_inter, Set.nonempty_iUnion, Set.mem_iUnion]
  rw [h_eq]
  exact MeasurableSet.iUnion fun i ↦ hF i U hU

/-- Precomposing a weakly measurable multifunction with a measurable map yields a weakly measurable
multifunction. -/
theorem IsWeaklyMeasurableMultifunction.comp_measurable {Ω' : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Ω] [TopologicalSpace X] {F : Ω → Set X}
    (hF : IsWeaklyMeasurableMultifunction F) {φ : Ω' → Ω} (hφ : Measurable φ) :
    IsWeaklyMeasurableMultifunction (fun ω' ↦ F (φ ω')) := by
  intro U hU
  have h_eq : {ω' | (F (φ ω') ∩ U).Nonempty} = φ ⁻¹' {ω | (F ω ∩ U).Nonempty} := rfl
  rw [h_eq]
  exact hφ (hF U hU)

/-- A multifunction `F : Ω → Set X` from a measurable space into a topological space is
closed-measurable if `{ω | (F ω ∩ C).Nonempty}` is measurable in `Ω` for every closed set
`C ⊆ X`. -/
def IsClosedMeasurableMultifunction [MeasurableSpace Ω] [TopologicalSpace X]
    (F : Ω → Set X) : Prop :=
  ∀ C : Set X, IsClosed C → MeasurableSet {ω | (F ω ∩ C).Nonempty}

/-- Equivalence characterization of `IsClosedMeasurableMultifunction`. -/
@[grind =]
lemma isClosedMeasurableMultifunction_iff [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} :
    IsClosedMeasurableMultifunction F ↔
      ∀ C : Set X, IsClosed C → MeasurableSet {ω | (F ω ∩ C).Nonempty} :=
  Iff.rfl

/-- Definitional unfolding of `IsClosedMeasurableMultifunction`. -/
lemma isClosedMeasurableMultifunction_def [MeasurableSpace Ω] [TopologicalSpace X]
    (F : Ω → Set X) :
    IsClosedMeasurableMultifunction F =
      ∀ C : Set X, IsClosed C → MeasurableSet {ω | (F ω ∩ C).Nonempty} :=
  propext isClosedMeasurableMultifunction_iff

/-- For a closed-measurable multifunction `F` and a closed set `C`, the hitting set
`{ω | (F ω ∩ C).Nonempty}` is measurable. -/
@[measurability]
lemma IsClosedMeasurableMultifunction.measurableSet_inter [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsClosedMeasurableMultifunction F) {C : Set X} (hC : IsClosed C) :
    MeasurableSet {ω | (F ω ∩ C).Nonempty} :=
  hF C hC

/-- In any pseudo-metric space, every open set is a countable union of closed sets, so every
closed-measurable multifunction is weakly measurable. -/
theorem IsClosedMeasurableMultifunction.isWeaklyMeasurable [MeasurableSpace Ω]
    [PseudoMetricSpace X] {F : Ω → Set X} (hF : IsClosedMeasurableMultifunction F) :
    IsWeaklyMeasurableMultifunction F := by
  intro U hU
  obtain ⟨C, hC_closed, -, hU_eq, -⟩ := hU.exists_iUnion_isClosed
  have h_eq : {ω | (F ω ∩ U).Nonempty} = ⋃ n : ℕ, {ω | (F ω ∩ C n).Nonempty} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hU_eq, Set.inter_iUnion, Set.nonempty_iUnion, Set.mem_iUnion]
  rw [h_eq]
  exact MeasurableSet.iUnion fun n ↦ hF (C n) (hC_closed n)

end WeaklyAndClosedMeasurable

section DistanceCharacterization

private lemma infDist_lt_iff_inter_ball_nonempty {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (h_ne : A.Nonempty) {x : X} {r : ℝ} :
    Metric.infDist x A < r ↔ (A ∩ Metric.ball x r).Nonempty := by
  rw [Metric.infDist_lt_iff h_ne]
  exact ⟨fun ⟨y, hyA, hxy⟩ ↦ ⟨y, hyA, by simpa only [mem_ball, dist_comm] using hxy⟩,
    fun ⟨y, hyA, hyx⟩ ↦ ⟨y, hyA, by simpa only [mem_ball, dist_comm] using hyx⟩⟩

private lemma open_eq_iUnion_dense_balls {X : Type*} [MetricSpace X]
    (d : ℕ → X) (hd : DenseRange d) {U : Set X} (hU : IsOpen U) :
    U = ⋃ p : {q : ℕ × ℕ // Metric.ball (d q.1) (((q.2 : ℝ) + 1)⁻¹) ⊆ U},
      Metric.ball (d p.1.1) (((p.1.2 : ℝ) + 1)⁻¹) := by
  ext z
  simp only [mem_iUnion, Subtype.exists, mem_ball]
  constructor
  · intro hz
    obtain ⟨ε, hε, h_sub⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd z) (((m : ℝ) + 1)⁻¹) hm_pos
    rw [one_div] at hm
    have h_ball_sub : Metric.ball (d k) (((m : ℝ) + 1)⁻¹) ⊆ U := by
      intro w hw
      apply h_sub
      rw [mem_ball] at hw ⊢
      have h_tri : dist w z ≤ dist w (d k) + dist (d k) z := dist_triangle _ _ _
      rw [dist_comm z (d k)] at hk
      linarith
    refine ⟨(k, m), h_ball_sub, ?_⟩
    simpa only [dist_comm] using hk
  · rintro ⟨q, hq, hz⟩
    exact hq hz

/-- Let `Ω` be a measurable space, let `X` be a separable metric space, and let `F : Ω → Set X`
be nonempty-valued. Then `F` is weakly measurable if and only if `ω ↦ Metric.infDist x (F ω)`
is measurable for every `x : X`. -/
theorem isWeaklyMeasurableMultifunction_iff_measurable_infDist
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) :
    IsWeaklyMeasurableMultifunction F ↔ ∀ x : X, Measurable (fun ω ↦ Metric.infDist x (F ω)) := by
  constructor
  · intro hF x
    refine measurable_of_Iio fun r ↦ ?_
    have h_eq : (fun ω ↦ Metric.infDist x (F ω)) ⁻¹' Set.Iio r =
        {ω | (F ω ∩ Metric.ball x r).Nonempty} := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
      exact infDist_lt_iff_inter_ball_nonempty (h_ne ω)
    rw [h_eq]
    exact hF (Metric.ball x r) Metric.isOpen_ball
  · intro h_dist U hU
    rcases isEmpty_or_nonempty X with _ | hX_ne
    · have h_eq : {ω | (F ω ∩ U).Nonempty} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨y, _⟩ ↦ isEmptyElim y
      rw [h_eq]
      exact MeasurableSet.empty
    · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
      let I := {q : ℕ × ℕ // Metric.ball (d q.1) (((q.2 : ℝ) + 1)⁻¹) ⊆ U}
      have hU_eq : U = ⋃ p : I, Metric.ball (d p.1.1) (((p.1.2 : ℝ) + 1)⁻¹) :=
        open_eq_iUnion_dense_balls d hd hU
      have h_eq : {ω | (F ω ∩ U).Nonempty} =
          ⋃ p : I, (fun ω ↦ Metric.infDist (d p.1.1) (F ω)) ⁻¹'
            Set.Iio (((p.1.2 : ℝ) + 1)⁻¹) := by
        ext ω
        conv_lhs => rw [hU_eq]
        simp only [mem_ofPred_eq, Set.inter_iUnion, Set.nonempty_iUnion, mem_iUnion, mem_preimage,
          mem_Iio]
        refine exists_congr fun p ↦ ?_
        exact (infDist_lt_iff_inter_ball_nonempty (h_ne ω)).symm
      rw [h_eq]
      exact MeasurableSet.iUnion fun p ↦ h_dist (d p.1.1) measurableSet_Iio

/-- If `F : Ω → Set X` is nonempty-valued and weakly measurable into a separable metric space,
then `ω ↦ Metric.infDist x (F ω)` is measurable for every `x : X`. -/
@[fun_prop]
lemma IsWeaklyMeasurableMultifunction.measurable_infDist
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X]
    {F : Ω → Set X} (hF : IsWeaklyMeasurableMultifunction F) (h_ne : ∀ ω, (F ω).Nonempty)
    (x : X) :
    Measurable (fun ω ↦ Metric.infDist x (F ω)) :=
  (isWeaklyMeasurableMultifunction_iff_measurable_infDist h_ne).mp hF x

end DistanceCharacterization

section KuratowskiRyllNardzewski

section BallRefinementHelpers

private lemma exists_ball_step {X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {A : Set X} {c : X} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h_ne : (A ∩ Metric.ball c r₂).Nonempty) :
    ∃ k : ℕ, (A ∩ (Metric.ball (d k) r₁ ∩ Metric.ball c r₂)).Nonempty := by
  obtain ⟨z, hzA, hzc⟩ := h_ne
  obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd z) r₁ hr₁
  exact ⟨k, z, hzA, by simpa only [mem_ball, dist_comm] using hk, hzc⟩

private lemma exists_ball_zero {X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {A : Set X} (h_ne : A.Nonempty) :
    ∃ k : ℕ, (A ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)).Nonempty := by
  obtain ⟨z, hz⟩ := h_ne
  obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd z) ((1 / 2 : ℝ) ^ 0) (by positivity)
  exact ⟨k, z, hz, by simpa only [mem_ball, dist_comm] using hk⟩

private noncomputable def krnData {Ω X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) :
    (n : ℕ) → (ω : Ω) → { k : ℕ // (F ω ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ n)).Nonempty }
  | 0, ω =>
      ⟨@Nat.find (fun k ↦ (F ω ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)).Nonempty)
          (Classical.decPred _) (exists_ball_zero d hd (h_ne ω)),
        @Nat.find_spec (fun k ↦ (F ω ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)).Nonempty)
          (Classical.decPred _) (exists_ball_zero d hd (h_ne ω))⟩
  | n + 1, ω =>
      let prev := krnData d hd h_ne n ω
      let h_step := exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (n + 1)) (by positivity) prev.2
      ⟨@Nat.find
          (fun k ↦ (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (n + 1)) ∩
            Metric.ball (d prev.1) ((1 / 2 : ℝ) ^ n))).Nonempty)
          (Classical.decPred _) h_step,
        (@Nat.find_spec
          (fun k ↦ (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (n + 1)) ∩
            Metric.ball (d prev.1) ((1 / 2 : ℝ) ^ n))).Nonempty)
          (Classical.decPred _) h_step).mono
            (Set.inter_subset_inter_right _ Set.inter_subset_left)⟩

private noncomputable def krnIndex {Ω X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (n : ℕ) (ω : Ω) : ℕ :=
  (krnData d hd h_ne n ω).1

private lemma krnIndex_ball_nonempty {Ω X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (n : ℕ) (ω : Ω) :
    (F ω ∩ Metric.ball (d (krnIndex d hd h_ne n ω)) ((1 / 2 : ℝ) ^ n)).Nonempty :=
  (krnData d hd h_ne n ω).2

private lemma krnIndex_step_inter_nonempty {Ω X : Type*} [MetricSpace X]
    (d : ℕ → X) (hd : DenseRange d) {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (n : ℕ) (ω : Ω) :
    (F ω ∩ (Metric.ball (d (krnIndex d hd h_ne (n + 1) ω)) ((1 / 2 : ℝ) ^ (n + 1)) ∩
      Metric.ball (d (krnIndex d hd h_ne n ω)) ((1 / 2 : ℝ) ^ n))).Nonempty :=
  @Nat.find_spec
    (fun k ↦ (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (n + 1)) ∩
      Metric.ball (d (krnData d hd h_ne n ω).1) ((1 / 2 : ℝ) ^ n))).Nonempty)
    (Classical.decPred _)
    (exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      (krnData d hd h_ne n ω).2)

private lemma measurable_krnIndex {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    (d : ℕ → X) (hd : DenseRange d) {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_meas : IsWeaklyMeasurableMultifunction F) (n : ℕ) :
    Measurable (krnIndex d hd h_ne n) := by
  classical
  induction n with
  | zero =>
    let p : Ω → ℕ → Prop := fun ω k ↦ (F ω ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)).Nonempty
    have hp : ∀ ω, ∃ k, p ω k := fun ω ↦ exists_ball_zero d hd (h_ne ω)
    have h_eq : krnIndex d hd h_ne 0 = fun ω ↦ Nat.find (hp ω) := by
      ext ω
      change @Nat.find (p ω) (Classical.decPred _) (hp ω) = _
      congr 1
    rw [h_eq]
    exact measurable_find hp fun k ↦ h_meas (Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)) Metric.isOpen_ball
  | succ m ih =>
    let p : Ω → ℕ → Prop := fun ω k ↦
      (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
        Metric.ball (d (krnIndex d hd h_ne m ω)) ((1 / 2 : ℝ) ^ m))).Nonempty
    have hp : ∀ ω, ∃ k, p ω k := fun ω ↦
      exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (m + 1)) (by positivity)
        (krnData d hd h_ne m ω).2
    have h_eq : krnIndex d hd h_ne (m + 1) = fun ω ↦ Nat.find (hp ω) := by
      ext ω
      change @Nat.find (p ω) (Classical.decPred _) (hp ω) = _
      congr 1
    rw [h_eq]
    refine measurable_find hp fun k ↦ ?_
    have h_set : {ω | p ω k} = ⋃ j : ℕ, (krnIndex d hd h_ne m ⁻¹' {j}) ∩
        {ω | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
          Metric.ball (d j) ((1 / 2 : ℝ) ^ m))).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, p]
      exact ⟨fun h ↦ ⟨krnIndex d hd h_ne m ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
    rw [h_set]
    exact MeasurableSet.iUnion fun j ↦ (ih (MeasurableSet.singleton j)).inter
      (h_meas _ (Metric.isOpen_ball.inter Metric.isOpen_ball))

end BallRefinementHelpers

/-- **Kuratowski–Ryll-Nardzewski measurable selection via explicit Cauchy ball refinement**:
let `Ω` be a measurable space, let `X` be a complete separable metric space equipped with its Borel
σ-algebra, and let `F : Ω → Set X` be a weakly measurable multifunction with nonempty closed values.
Then there exist measurable approximate selectors `f : ℕ → Ω → X` (from recursive
first-hitting-time ball refinement) and a measurable selector `s : Ω → X` satisfying
`(F ω ∩ Metric.ball (f n ω) ((1 / 2 : ℝ) ^ n)).Nonempty`,
`dist (f (n + 1) ω) (f n ω) < 3 * (1 / 2 : ℝ) ^ (n + 1)`, `f n ω → s ω`, and `s ω ∈ F ω`. -/
theorem kuratowskiRyllNardzewski_cauchy_refinement {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsWeaklyMeasurableMultifunction F) :
    ∃ (f : ℕ → Ω → X) (s : Ω → X),
      (∀ n, Measurable (f n)) ∧
      (∀ n ω, (F ω ∩ Metric.ball (f n ω) ((1 / 2 : ℝ) ^ n)).Nonempty) ∧
      (∀ n ω, dist (f (n + 1) ω) (f n ω) < 3 * (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ ω, Filter.Tendsto (fun n ↦ f n ω) Filter.atTop (nhds (s ω))) ∧
      Measurable s ∧ ∀ ω, s ω ∈ F ω := by
  -- Step 1: Handle empty `Ω` and construct the measurable dense-ball refinement sequence `fₙ`.
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact ⟨fun _ ↦ isEmptyElim, isEmptyElim, fun _ ↦ measurable_of_empty _,
      fun _ ω ↦ isEmptyElim ω, fun _ ω ↦ isEmptyElim ω, fun ω ↦ isEmptyElim ω,
      measurable_of_empty _, fun ω ↦ isEmptyElim ω⟩
  · have : Nonempty X := (h_ne ω₀).nonempty
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    let f : ℕ → Ω → X := fun n ω ↦ d (krnIndex d hd h_ne n ω)
    have hf_meas : ∀ n, Measurable (f n) := fun n ↦
      (measurable_of_countable d).comp (measurable_krnIndex d hd h_ne h_meas n)
    have hf_ball : ∀ n ω, (F ω ∩ Metric.ball (f n ω) ((1 / 2 : ℝ) ^ n)).Nonempty :=
      fun n ω ↦ krnIndex_ball_nonempty d hd h_ne n ω
    -- Step 2: Establish the geometric step bound and Cauchy convergence of `n ↦ f n ω`.
    have hf_step : ∀ n ω, dist (f (n + 1) ω) (f n ω) < 3 * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n ω
      obtain ⟨z, _, hz₁, hz₀⟩ := krnIndex_step_inter_nonempty d hd h_ne n ω
      rw [mem_ball] at hz₁ hz₀
      have h_tri : dist (f (n + 1) ω) (f n ω) ≤ dist (f (n + 1) ω) z + dist z (f n ω) :=
        dist_triangle _ _ _
      rw [dist_comm (f (n + 1) ω) z] at h_tri
      have h_pow : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith
    have h_cauchy : ∀ ω, CauchySeq (fun n ↦ f n ω) := by
      intro ω
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (3 / 2 : ℝ) (by norm_num) fun n ↦ ?_
      have h_lt := hf_step n ω
      rw [dist_comm] at h_lt
      have h_eq : (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = 3 * (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith
    -- Step 3: Take the pointwise limit `s` and prove measurability and `s ω ∈ F ω`.
    let s : Ω → X := fun ω ↦ Classical.choose (cauchySeq_tendsto_of_complete (h_cauchy ω))
    have hs_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ f n ω) Filter.atTop (nhds (s ω)) :=
      fun ω ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (h_cauchy ω))
    have hs_meas : Measurable s :=
      measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hs_tendsto)
    have hs_mem : ∀ ω, s ω ∈ F ω := by
      intro ω
      let z : ℕ → X := fun n ↦ (hf_ball n ω).choose
      have hz_mem : ∀ n, z n ∈ F ω := fun n ↦ (hf_ball n ω).choose_spec.1
      have hz_ball : ∀ n, dist (z n) (f n ω) < (1 / 2 : ℝ) ^ n := fun n ↦ by
        simpa only [z, mem_ball] using (hf_ball n ω).choose_spec.2
      have hz_tendsto : Filter.Tendsto z Filter.atTop (nhds (s ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hs_tendsto ω) (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have h1 : dist (f n ω) (s ω) < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
        have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₂ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
        have h3 : dist (z n) (f n ω) < ε / 2 := lt_of_lt_of_le (hz_ball n) (le_trans h2 hN₂.le)
        have h_tri : dist (z n) (s ω) ≤ dist (z n) (f n ω) + dist (f n ω) (s ω) :=
          dist_triangle _ _ _
        linarith
      exact (h_closed ω).mem_of_tendsto hz_tendsto (Filter.Eventually.of_forall hz_mem)
    exact ⟨f, s, hf_meas, hf_ball, hf_step, hs_tendsto, hs_meas, hs_mem⟩

/-- **Kuratowski–Ryll-Nardzewski measurable selection theorem**: every nonempty closed-valued weakly
measurable multifunction from a measurable space `Ω` into a Polish Borel space `X` admits a
measurable selector `s : Ω → X`. -/
theorem kuratowskiRyllNardzewski_exists_selector {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsWeaklyMeasurableMultifunction F) :
    ∃ s : Ω → X, Measurable s ∧ ∀ ω, s ω ∈ F ω := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨_, s, _, _, _, _, hs_meas, hs_mem⟩ :=
    kuratowskiRyllNardzewski_cauchy_refinement h_ne h_closed h_meas
  exact ⟨s, hs_meas, hs_mem⟩

end KuratowskiRyllNardzewski

section CastaingRepresentation

/-- A sequence `s : ℕ → Ω → X` is a Castaing representation of a multifunction `F : Ω → Set X`
if each `s n` is a measurable selector of `F` and `closure (Set.range (fun n ↦ s n ω)) = F ω`
for every `ω : Ω`. -/
def IsCastaingRepresentation {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] (F : Ω → Set X) (s : ℕ → Ω → X) : Prop :=
  (∀ n, Measurable (s n)) ∧ (∀ n ω, s n ω ∈ F ω) ∧
    ∀ ω, closure (Set.range (fun n ↦ s n ω)) = F ω

/-- Equivalence characterization of `IsCastaingRepresentation`. -/
@[grind =]
lemma isCastaingRepresentation_iff {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X} :
    IsCastaingRepresentation F s ↔
      (∀ n, Measurable (s n)) ∧ (∀ n ω, s n ω ∈ F ω) ∧
        ∀ ω, closure (Set.range (fun n ↦ s n ω)) = F ω :=
  Iff.rfl

/-- Definitional unfolding of `IsCastaingRepresentation`. -/
lemma isCastaingRepresentation_def {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] (F : Ω → Set X) (s : ℕ → Ω → X) :
    IsCastaingRepresentation F s =
      ((∀ n, Measurable (s n)) ∧ (∀ n ω, s n ω ∈ F ω) ∧
        ∀ ω, closure (Set.range (fun n ↦ s n ω)) = F ω) :=
  propext isCastaingRepresentation_iff

/-- Each selector in a Castaing representation is measurable. -/
lemma IsCastaingRepresentation.measurable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X}
    (hs : IsCastaingRepresentation F s) (n : ℕ) :
    Measurable (s n) :=
  hs.1 n

/-- Each selector in a Castaing representation takes values in `F ω`. -/
lemma IsCastaingRepresentation.mem {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X}
    (hs : IsCastaingRepresentation F s) (n : ℕ) (ω : Ω) :
    s n ω ∈ F ω :=
  hs.2.1 n ω

/-- The range closure of a Castaing representation equals `F ω` for each `ω`. -/
lemma IsCastaingRepresentation.closure_range {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X}
    (hs : IsCastaingRepresentation F s) (ω : Ω) :
    closure (Set.range (fun n ↦ s n ω)) = F ω :=
  hs.2.2 ω

/-- Any multifunction admitting a Castaing representation into a space with measurable open sets is
weakly measurable. -/
theorem IsCastaingRepresentation.isWeaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {F : Ω → Set X} {s : ℕ → Ω → X} (hs : IsCastaingRepresentation F s) :
    IsWeaklyMeasurableMultifunction F := by
  intro U hU
  have h_eq : {ω | (F ω ∩ U).Nonempty} = ⋃ n : ℕ, (s n) ⁻¹' U := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [← hs.2.2 ω, closure_inter_open_nonempty_iff hU]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨s n ω, ⟨n, rfl⟩, hn⟩⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun n ↦ hs.1 n hU.measurableSet

/-- **Castaing representation theorem**: for a nonempty closed-valued multifunction `F : Ω → Set X`
into a Polish Borel space `X`, `F` is weakly measurable if and only if `F` admits a Castaing
representation. -/
theorem castaingRepresentation_iff_weaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω)) :
    IsWeaklyMeasurableMultifunction F ↔ ∃ s : ℕ → Ω → X, IsCastaingRepresentation F s := by
  constructor
  · intro hF
    obtain ⟨s, hs_meas, hs_mem, hs_dense⟩ :=
      _root_.MeasureTheory.exists_castaing_seq h_ne h_closed
        (isWeaklyMeasurableMultifunction_iff_isEffrosMeasurable.mp hF)
    exact ⟨s, hs_meas, hs_mem, fun ω ↦ (hs_dense ω).symm⟩
  · rintro ⟨s, hs⟩
    exact hs.isWeaklyMeasurable

end CastaingRepresentation

section CaratheodoryAndFilippov

/-- A function `g : Ω → U → Y` is a Carathéodory map if `ω ↦ g ω u` is measurable for every
`u : U` and `g ω` is continuous for every `ω : Ω`. -/
def IsCaratheodory {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U] [TopologicalSpace Y]
    [MeasurableSpace Y] (g : Ω → U → Y) : Prop :=
  (∀ u : U, Measurable (fun ω ↦ g ω u)) ∧ (∀ ω : Ω, Continuous (g ω))

/-- Equivalence characterization of `IsCaratheodory`. -/
@[grind =]
lemma isCaratheodory_iff {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → U → Y} :
    IsCaratheodory g ↔ (∀ u : U, Measurable (fun ω ↦ g ω u)) ∧ (∀ ω : Ω, Continuous (g ω)) :=
  Iff.rfl

/-- Definitional unfolding of `IsCaratheodory`. -/
lemma isCaratheodory_def {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] (g : Ω → U → Y) :
    IsCaratheodory g =
      ((∀ u : U, Measurable (fun ω ↦ g ω u)) ∧ (∀ ω : Ω, Continuous (g ω))) :=
  propext isCaratheodory_iff

/-- Fixing the second argument of a Carathéodory map yields a measurable map in `ω`. -/
lemma IsCaratheodory.measurable {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → U → Y} (hg : IsCaratheodory g) (u : U) :
    Measurable (fun ω ↦ g ω u) :=
  hg.1 u

/-- Fixing the first argument of a Carathéodory map yields a continuous map in `u`. -/
lemma IsCaratheodory.continuous {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → U → Y} (hg : IsCaratheodory g) (ω : Ω) :
    Continuous (g ω) :=
  hg.2 ω

/-- **Carathéodory joint measurability**: if `g : Ω → U → Y` is a Carathéodory map from a
separable pseudo-metrizable Borel space `U` into a pseudo-metrizable Borel space `Y`, and
`u : Ω → U` is measurable, then `ω ↦ g ω (u ω)` is measurable. -/
theorem measurable_caratheodory_comp {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [SeparableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : Ω → U → Y} (hg : IsCaratheodory g) {u : Ω → U} (hu : Measurable u) :
    Measurable (fun ω ↦ g ω (u ω)) := by
  classical
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U
  -- Step 1: Handle empty `Ω` and pick a dense sequence `{d k}` in `U`.
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact measurable_of_empty _
  · have : Nonempty U := ⟨u ω₀⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq U
    have h_ex : ∀ (n : ℕ) (ω : Ω), ∃ k : ℕ, dist (u ω) (d k) < ((n : ℝ) + 1)⁻¹ := fun n ω ↦
      Metric.mem_closure_range_iff.mp (hd (u ω)) (((n : ℝ) + 1)⁻¹) (by positivity)
    -- Step 2: Approximate `u` by measurable step functions `uₙ ω = d (Nat.find (h_ex n ω))`.
    let idx : ℕ → Ω → ℕ := fun n ω ↦ Nat.find (h_ex n ω)
    have h_idx_meas : ∀ n : ℕ, Measurable (idx n) := by
      intro n
      refine measurable_find (h_ex n) fun k ↦ ?_
      have h_eq : {ω | dist (u ω) (d k) < ((n : ℝ) + 1)⁻¹} =
          u ⁻¹' Metric.ball (d k) (((n : ℝ) + 1)⁻¹) := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball]
      rw [h_eq]
      exact hu Metric.isOpen_ball.measurableSet
    let uₙ : ℕ → Ω → U := fun n ω ↦ d (idx n ω)
    have h_g_approx_meas : ∀ n : ℕ, Measurable (fun ω ↦ g ω (uₙ n ω)) := by
      intro n A hA
      have h_eq : (fun ω ↦ g ω (uₙ n ω)) ⁻¹' A =
          ⋃ k : ℕ, (idx n ⁻¹' {k}) ∩ ((fun ω ↦ g ω (d k)) ⁻¹' A) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, uₙ]
        exact ⟨fun h ↦ ⟨idx n ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
      rw [h_eq]
      exact MeasurableSet.iUnion fun k ↦
        (h_idx_meas n (MeasurableSet.singleton k)).inter (hg.1 (d k) hA)
    -- Step 3: Pass to the pointwise limit using continuity of `g ω`.
    have h_tendsto : ∀ ω : Ω,
        Filter.Tendsto (fun n ↦ g ω (uₙ n ω)) Filter.atTop (nhds (g ω (u ω))) := by
      intro ω
      have hu_tendsto : Filter.Tendsto (fun n ↦ uₙ n ω) Filter.atTop (nhds (u ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have h_spec : dist (u ω) (d (idx n ω)) < ((n : ℝ) + 1)⁻¹ := Nat.find_spec (h_ex n ω)
        have h_le : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
        rw [one_div] at hN
        rw [dist_comm]
        exact lt_trans h_spec (lt_of_le_of_lt h_le hN)
      exact (hg.2 ω).continuousAt.tendsto.comp hu_tendsto
    exact measurable_of_tendsto_metrizable h_g_approx_meas (tendsto_pi_nhds.mpr h_tendsto)

private lemma compact_fiber_inter_closed_iff {Ω U Y : Type*} [MeasurableSpace Ω]
    [MetricSpace U] [MeasurableSpace U] [MetricSpace Y] [MeasurableSpace Y]
    {F : Ω → Set U} (hF_comp : ∀ ω, IsCompact (F ω))
    {g : Ω → U → Y} (hg : IsCaratheodory g) {y : Ω → Y}
    {s : ℕ → Ω → U} (hs : IsCastaingRepresentation F s)
    {K : Set U} (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (ω : Ω) :
    ({u ∈ F ω | g ω u = y ω} ∩ K).Nonempty ↔
      ∀ n : ℕ, ∃ k : ℕ, Metric.infDist (s k ω) K < ((n : ℝ) + 1)⁻¹ ∧
        dist (g ω (s k ω)) (y ω) < ((n : ℝ) + 1)⁻¹ := by
  constructor
  · rintro ⟨u, ⟨huF, hug⟩, huK⟩ n
    have hr : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuous_iff.mp (hg.2 ω) u (((n : ℝ) + 1)⁻¹) hr
    have hη : (0 : ℝ) < min (((n : ℝ) + 1)⁻¹) δ := lt_min hr hδ
    have hu_cl : u ∈ closure (Set.range (fun k ↦ s k ω)) := by
      rw [hs.2.2 ω]
      exact huF
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp hu_cl (min (((n : ℝ) + 1)⁻¹) δ) hη
    refine ⟨k, ?_, ?_⟩
    · have h_inf : Metric.infDist (s k ω) K ≤ dist (s k ω) u := Metric.infDist_le_dist_of_mem huK
      rw [dist_comm] at h_inf
      exact lt_of_le_of_lt h_inf (lt_of_lt_of_le hk (min_le_left _ _))
    · rw [← hug]
      exact hδ_cont (s k ω) (by rw [dist_comm]; exact lt_of_lt_of_le hk (min_le_right _ _))
  · intro h_approx
    choose k hk_inf hk_dist using h_approx
    let uSeq : ℕ → U := fun n ↦ s (k n) ω
    have huSeq_mem : ∀ n, uSeq n ∈ F ω := fun n ↦ hs.2.1 (k n) ω
    obtain ⟨u, huF, φ, hφ_mono, hu_tendsto⟩ := (hF_comp ω).isSeqCompact huSeq_mem
    have h_inv_tendsto : Filter.Tendsto (fun m : ℕ ↦ ((φ m : ℝ) + 1)⁻¹)
        Filter.atTop (nhds (0 : ℝ)) := by
      have h_base : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h_base.comp hφ_mono.tendsto_atTop
    have h_inf_zero : Metric.infDist u K = 0 := by
      have h_inf_tendsto : Filter.Tendsto (fun m ↦ Metric.infDist (uSeq (φ m)) K)
          Filter.atTop (nhds (Metric.infDist u K)) :=
        (Metric.continuous_infDist_pt (s := K)).continuousAt.tendsto.comp hu_tendsto
      refine tendsto_nhds_unique h_inf_tendsto ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_tendsto
        (fun _ ↦ Metric.infDist_nonneg) (fun m ↦ (hk_inf (φ m)).le)
    have huK : u ∈ K := (hK_closed.mem_iff_infDist_zero hK_ne).mpr h_inf_zero
    have h_dist_zero : dist (g ω u) (y ω) = 0 := by
      have h_dist_tendsto : Filter.Tendsto (fun m ↦ dist (g ω (uSeq (φ m))) (y ω))
          Filter.atTop (nhds (dist (g ω u) (y ω))) :=
        ((hg.2 ω).continuousAt.tendsto.comp hu_tendsto).dist tendsto_const_nhds
      refine tendsto_nhds_unique h_dist_tendsto ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_tendsto
        (fun _ ↦ dist_nonneg) (fun m ↦ (hk_dist (φ m)).le)
    exact ⟨u, ⟨huF, dist_eq_zero.mp h_dist_zero⟩, huK⟩

/-- **Filippov fiber measurability lemma**: let `F : Ω → Set U` be a weakly measurable
multifunction with nonempty compact values in a Polish Borel space `U`, let `g : Ω → U → Y` be a
Carathéodory map into a second-countable metric Borel space `Y`, and let `y : Ω → Y` be
measurable. Then the implicit solution fiber `ω ↦ {u ∈ F ω | g ω u = y ω}` is weakly
measurable. -/
theorem isWeaklyMeasurableMultifunction_compact_fiber {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (hF_ne : ∀ ω, (F ω).Nonempty) (hF_comp : ∀ ω, IsCompact (F ω))
    (hF_meas : IsWeaklyMeasurableMultifunction F)
    {g : Ω → U → Y} (hg : IsCaratheodory g) {y : Ω → Y} (hy : Measurable y) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ {u ∈ F ω | g ω u = y ω}) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable U
  -- Step 1: Obtain a Castaing representation of `F` and show closed-set hitting measurability.
  have hF_closed : ∀ ω, IsClosed (F ω) := fun ω ↦ (hF_comp ω).isClosed
  obtain ⟨s, hs⟩ := (castaingRepresentation_iff_weaklyMeasurable hF_ne hF_closed).mp hF_meas
  have h_closed_hit : ∀ K : Set U, IsClosed K → K.Nonempty →
      MeasurableSet {ω | ({u ∈ F ω | g ω u = y ω} ∩ K).Nonempty} := by
    intro K hK_closed hK_ne
    have h_eq : {ω | ({u ∈ F ω | g ω u = y ω} ∩ K).Nonempty} =
        ⋂ n : ℕ, ⋃ k : ℕ,
          ((fun ω ↦ Metric.infDist (s k ω) K) ⁻¹' Set.Iio (((n : ℝ) + 1)⁻¹)) ∩
          ((fun ω ↦ dist (g ω (s k ω)) (y ω)) ⁻¹' Set.Iio (((n : ℝ) + 1)⁻¹)) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, mem_Iio]
      exact compact_fiber_inter_closed_iff hF_comp hg hs hK_closed hK_ne ω
    rw [h_eq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
    have h_inf_meas : Measurable (fun ω ↦ Metric.infDist (s k ω) K) :=
      (Metric.continuous_infDist_pt (s := K)).measurable.comp (hs.1 k)
    have h_g_meas : Measurable (fun ω ↦ g ω (s k ω)) :=
      measurable_caratheodory_comp hg (hs.1 k)
    have h_dist_meas : Measurable (fun ω ↦ dist (g ω (s k ω)) (y ω)) :=
      h_g_meas.dist hy
    exact (h_inf_meas measurableSet_Iio).inter (h_dist_meas measurableSet_Iio)
  -- Step 2: Decompose any open `V ⊆ U` into a countable union of closed sets.
  intro V hV
  obtain ⟨C, hC_closed, -, hV_eq, -⟩ := hV.exists_iUnion_isClosed
  have h_eq : {ω | ({u ∈ F ω | g ω u = y ω} ∩ V).Nonempty} =
      ⋃ n : ℕ, {ω | ({u ∈ F ω | g ω u = y ω} ∩ C n).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, ← hV_eq, Set.inter_iUnion, Set.nonempty_iUnion, mem_iUnion]
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rcases (C n).eq_empty_or_nonempty with hCn | hCn_ne
  · simp only [hCn, Set.inter_empty, Set.not_nonempty_empty, Set.ofPred_false, MeasurableSet.empty]
  · exact h_closed_hit (C n) (hC_closed n) hCn_ne

/-- **Filippov's implicit measurable-selection lemma**: let `F : Ω → Set U` be a weakly measurable
multifunction with nonempty compact values in a Polish Borel space `U`, let `g : Ω → U → Y` be a
Carathéodory map into a second-countable metric Borel space `Y`, and let `y : Ω → Y` be
measurable with `y ω ∈ g ω '' F ω` for all `ω : Ω`. Then there exists a measurable selector
`u : Ω → U` such that `u ω ∈ F ω` and `g ω (u ω) = y ω` for every `ω : Ω`. -/
theorem filippov_implicit_measurable_selection {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (hF_ne : ∀ ω, (F ω).Nonempty) (hF_comp : ∀ ω, IsCompact (F ω))
    (hF_meas : IsWeaklyMeasurableMultifunction F)
    {g : Ω → U → Y} (hg : IsCaratheodory g) {y : Ω → Y} (hy : Measurable y)
    (hy_mem : ∀ ω, y ω ∈ g ω '' F ω) :
    ∃ u : Ω → U, Measurable u ∧ ∀ ω, u ω ∈ F ω ∧ g ω (u ω) = y ω := by
  let G : Ω → Set U := fun ω ↦ {u ∈ F ω | g ω u = y ω}
  have hG_ne : ∀ ω, (G ω).Nonempty := fun ω ↦ by
    obtain ⟨u, huF, hug⟩ := hy_mem ω
    exact ⟨u, huF, hug⟩
  have hG_closed : ∀ ω, IsClosed (G ω) := fun ω ↦
    (hF_comp ω).isClosed.inter (isClosed_singleton.preimage (hg.2 ω))
  have hG_meas : IsWeaklyMeasurableMultifunction G :=
    isWeaklyMeasurableMultifunction_compact_fiber hF_ne hF_comp hF_meas hg hy
  exact kuratowskiRyllNardzewski_exists_selector hG_ne hG_closed hG_meas

end CaratheodoryAndFilippov

section MeasurableGraph

/-- If `F : Ω → Set X` is a nonempty closed-valued weakly measurable multifunction into a Polish
Borel space `X`, then its graph `{p : Ω × X | p.2 ∈ F p.1}` is measurable in the product
σ-algebra on `Ω × X`. -/
@[measurability]
theorem measurableSet_graph_of_isWeaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsWeaklyMeasurableMultifunction F) :
    MeasurableSet {p : Ω × X | p.2 ∈ F p.1} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have h_inf_meas : ∀ x : X, Measurable (fun ω ↦ Metric.infDist x (F ω)) :=
    (isWeaklyMeasurableMultifunction_iff_measurable_infDist h_ne).mp h_meas
  let G : Ω × X → X → ℝ := fun p x ↦ Metric.infDist x (F p.1)
  have hG_car : IsCaratheodory G :=
    ⟨fun x ↦ (h_inf_meas x).comp measurable_fst, fun p ↦ Metric.continuous_infDist_pt (F p.1)⟩
  have h_joint_meas : Measurable (fun p : Ω × X ↦ Metric.infDist p.2 (F p.1)) :=
    measurable_caratheodory_comp hG_car measurable_snd
  have h_eq : {p : Ω × X | p.2 ∈ F p.1} =
      (fun p : Ω × X ↦ Metric.infDist p.2 (F p.1)) ⁻¹' {0} := by
    ext p
    exact (h_closed p.1).mem_iff_infDist_zero (h_ne p.1)
  rw [h_eq]
  exact h_joint_meas (MeasurableSet.singleton 0)

end MeasurableGraph

section NonVacuityAndSharpness

private lemma infDist_Icc_eq {a b x : ℝ} (hab : a ≤ b) :
    Metric.infDist x (Set.Icc a b) = max 0 (max (a - x) (x - b)) := by
  have h_ne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  refine le_antisymm ?_ ((Metric.le_infDist h_ne).mpr fun z hz ↦ ?_)
  · by_cases hxa : x < a
    · calc
        Metric.infDist x (Set.Icc a b) ≤ dist x a := Metric.infDist_le_dist_of_mem ⟨le_rfl, hab⟩
        _ = a - x := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]; ring
        _ ≤ max 0 (max (a - x) (x - b)) := le_trans (le_max_left _ _) (le_max_right _ _)
    · push Not at hxa
      by_cases hxb : x ≤ b
      · have h0 : Metric.infDist x (Set.Icc a b) = 0 :=
          Metric.infDist_zero_of_mem ⟨hxa, hxb⟩
        rw [h0]
        exact le_max_left _ _
      · push Not at hxb
        calc
          Metric.infDist x (Set.Icc a b) ≤ dist x b :=
            Metric.infDist_le_dist_of_mem ⟨hab, le_rfl⟩
          _ = x - b := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxb)]
          _ ≤ max 0 (max (a - x) (x - b)) := le_trans (le_max_right _ _) (le_max_right _ _)
  · rw [Real.dist_eq]
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · have ha : a ≤ z := hz.1
      have h_abs : z - x ≤ |x - z| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    · have hb : z ≤ b := hz.2
      have h_abs : x - z ≤ |x - z| := le_abs_self _
      linarith

private theorem isWeaklyMeasurableMultifunction_Icc_abs :
    IsWeaklyMeasurableMultifunction (fun ω : ℝ ↦ Set.Icc (-|ω| - 1) (|ω| + 1)) := by
  refine (isWeaklyMeasurableMultifunction_iff_measurable_infDist
    (F := fun ω : ℝ ↦ Set.Icc (-|ω| - 1) (|ω| + 1))
    (fun ω ↦ ⟨0, by linarith [abs_nonneg ω], by linarith [abs_nonneg ω]⟩)).mpr fun x ↦ ?_
  have h_eq : (fun ω : ℝ ↦ Metric.infDist x (Set.Icc (-|ω| - 1) (|ω| + 1))) =
      fun ω : ℝ ↦ max 0 (max ((-|ω| - 1) - x) (x - (|ω| + 1))) := by
    ext ω
    exact infDist_Icc_eq (by linarith [abs_nonneg ω])
  rw [h_eq]
  have h_cont : Continuous (fun ω : ℝ ↦ max (0 : ℝ) (max ((-|ω| - 1) - x) (x - (|ω| + 1)))) := by
    fun_prop
  exact h_cont.measurable

private theorem isCaratheodory_sq_add :
    IsCaratheodory (fun (ω u : ℝ) ↦ u ^ 2 + ω) :=
  ⟨fun _ ↦ (continuous_const.add continuous_id).measurable,
    fun _ ↦ (continuous_pow 2).add continuous_const⟩

-- Concrete non-vacuity check for `filippov_implicit_measurable_selection`:
-- `F ω = [-|ω| - 1, |ω| + 1]`, `g ω u = u^2 + ω`, and `y ω = ω + (|ω| / 2)^2`.
example :
    ∃ u : ℝ → ℝ, Measurable u ∧
      ∀ ω, u ω ∈ Set.Icc (-|ω| - 1) (|ω| + 1) ∧ u ω ^ 2 + ω = ω + (|ω| / 2) ^ 2 :=
  filippov_implicit_measurable_selection
    (F := fun ω : ℝ ↦ Set.Icc (-|ω| - 1) (|ω| + 1))
    (g := fun (ω u : ℝ) ↦ u ^ 2 + ω)
    (fun ω ↦ ⟨0, by linarith [abs_nonneg ω], by linarith [abs_nonneg ω]⟩)
    (fun _ ↦ isCompact_Icc)
    isWeaklyMeasurableMultifunction_Icc_abs
    isCaratheodory_sq_add
    (continuous_id.add ((continuous_abs.div_const 2).pow 2)).measurable
    (fun ω ↦ ⟨|ω| / 2, ⟨by linarith [abs_nonneg ω], by linarith [abs_nonneg ω]⟩, by ring⟩)

-- Sharpness check: under the pullback σ-algebra of `x ↦ x ^ 2`, `x ↦ {x}` is nonempty and
-- compact-valued, yet fails to be weakly measurable.
example :
    (∀ x : ℝ, ({x} : Set ℝ).Nonempty) ∧
    (∀ x : ℝ, IsCompact ({x} : Set ℝ)) ∧
    ¬ @IsWeaklyMeasurableMultifunction ℝ ℝ
      (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) inferInstance (fun x ↦ {x}) :=
  ⟨fun x ↦ Set.singleton_nonempty x, fun _ ↦ isCompact_singleton,
    _root_.MeasureTheory.not_isEffrosMeasurable_singleton_comap_sq⟩

/-- Negative sharpness counterexample: on `ℝ` endowed with the pullback σ-algebra under
`x ↦ x ^ 2`, the singleton multifunction `x ↦ {x}` admits no measurable selector. -/
theorem not_exists_measurable_selection_singleton_comap_sq :
    ¬ ∃ s : ℝ → ℝ,
      @Measurable ℝ ℝ (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) inferInstance s ∧
      ∀ x, s x ∈ ({x} : Set ℝ) := by
  rintro ⟨s, hs_meas, hs_mem⟩
  have hs_id : s = id := funext fun x ↦ Set.mem_singleton_iff.mp (hs_mem x)
  rw [hs_id] at hs_meas
  have h_pre : @MeasurableSet ℝ (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance)
      (id ⁻¹' Set.Iio (0 : ℝ)) :=
    hs_meas measurableSet_Iio
  rcases h_pre with ⟨t, _, ht⟩
  have h_neg : (-1 : ℝ) ∈ (fun x : ℝ ↦ x ^ 2) ⁻¹' t := by
    rw [ht]
    exact neg_one_lt_zero
  have h_pos : (1 : ℝ) ∈ (fun x : ℝ ↦ x ^ 2) ⁻¹' t := by
    simpa only [mem_preimage, even_two, Even.neg_pow, one_pow] using h_neg
  rw [ht] at h_pos
  exact not_lt.mpr zero_le_one h_pos

end NonVacuityAndSharpness

end PaperLib.MeasureTheory.Selection.MeasurableMultifunction
