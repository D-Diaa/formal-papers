/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.Polish

import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Kuratowski–Ryll-Nardzewski Selection, Castaing Representation, and Filippov's Lemma

This module develops the measurable selection theory of set-valued maps (multifunctions)
$F : \Omega \to \mathcal{P}(X)$ from a measurable space into a metric or Polish Borel space under
`PaperLib.MeasureTheory.Selection`:

1. **Weakly (Effros) measurable and closed-measurable multifunctions**: definitions, projection and
   closure properties (constants, singletons, pointwise closures, countable unions, measurable
   precomposition, $\sigma$-algebra monotonicity), and the implication from closed-hitting to
   open-hitting measurability in pseudo-metric spaces.
2. **Metric characterizations**: equivalence of weak measurability with measurability of hitting
   events for open balls centered along a countable dense sequence with positive rational radii,
   and equivalence with measurability of the distance functions $\omega \mapsto \mathrm{dist}(x,
   F(\omega))$ in separable metric spaces.
3. **Kuratowski–Ryll-Nardzewski measurable selection theorem**: an explicit lexicographic
   `Nat.find` construction on $2^{-n}$-balls producing a Cauchy sequence of measurable approximate
   selectors converging pointwise to a measurable selector in complete separable metric spaces
   (`PaperLib.MeasureTheory.Selection.kuratowskiRyllNardzewski_cauchy_sequence`), complementing
   `TauCeti.exists_measurable_forall_mem` on general Polish Borel spaces.
4. **Castaing's dense countable representation theorem and graph measurability**: equivalence
   between weak measurability and existence of a countable dense sequence of measurable selectors
   for nonempty closed-valued multifunctions into Polish Borel spaces, together with measurability
   of the multifunction graph in the product $\sigma$-algebra.
5. **Carathéodory maps and Filippov's implicit measurable inverse lemma**: superposition
   measurability for Carathéodory maps $g(\omega, u(\omega))$, weak measurability of compact
   solution fibers $\{u \in F(\omega) \mid g(\omega, u) = y(\omega)\}$, and existence of
   measurable implicit inverses.
6. **Internal non-vacuity and sharpness checks**: concrete examples on $\mathbb{R}$ and pullback
   $\sigma$-algebra counterexamples showing that weak measurability cannot be omitted.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.Selection.IsWeaklyMeasurableMultifunction`: open-hitting (weak / Effros)
  measurability of a multifunction into a topological space.
- `PaperLib.MeasureTheory.Selection.IsClosedMeasurableMultifunction`: closed-hitting measurability
  of a multifunction into a topological space.
- `PaperLib.MeasureTheory.Selection.IsCastaingSequence`: dense countable sequence of measurable
  selectors representing a multifunction pointwise by closure.
- `PaperLib.MeasureTheory.Selection.IsCaratheodoryMap`: maps measurable in the first variable and
  continuous in the second variable.

## Main results

- `PaperLib.MeasureTheory.Selection.IsClosedMeasurableMultifunction.isWeaklyMeasurable`,
  `PaperLib.MeasureTheory.Selection.isClosedMeasurableMultifunction_const`,
  `PaperLib.MeasureTheory.Selection.isClosedMeasurableMultifunction_singleton`: closed-hitting
  producers and implication to weak measurability.
- `PaperLib.MeasureTheory.Selection.isWeaklyMeasurableMultifunction_iff_measurable_ball_hit`,
  `PaperLib.MeasureTheory.Selection.isWeaklyMeasurableMultifunction_iff_measurable_infDist`:
  rational-ball and distance-function characterizations of weak measurability.
- `PaperLib.MeasureTheory.Selection.kuratowskiRyllNardzewski_cauchy_sequence`: direct
  $2^{-n}$-ball lexicographic Cauchy construction for Kuratowski–Ryll-Nardzewski selection.
- `PaperLib.MeasureTheory.Selection.castaingRepresentation_iff_weaklyMeasurable`,
  `PaperLib.MeasureTheory.Selection.castaingRepresentation_iff_exists_isCastaingSequence`,
  `PaperLib.MeasureTheory.Selection.measurableSet_graph_of_weaklyMeasurable`: Castaing
  representation and graph measurability.
- `PaperLib.MeasureTheory.Selection.measurable_caratheodory_comp`,
  `PaperLib.MeasureTheory.Selection.isWeaklyMeasurableMultifunction_compact_fiber`,
  `PaperLib.MeasureTheory.Selection.filippov_implicitMeasurable_selector`: Carathéodory
  superposition measurability and Filippov's implicit measurable selection lemma.

## References

* [A. S. Kechris, *Classical descriptive set theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Ch. II, Section 12.C, Theorem 12.13,
  doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. II, Ch. 6, Section 6.9 (Theorem 6.9.3 and Lemma 6.9.1), doi:10.1007/978-3-540-34514-5,
  ISBN 978-3-540-34513-8.

## Tags

measurable selection, Kuratowski–Ryll-Nardzewski, Castaing representation, Filippov lemma,
Carathéodory map, Effros measurability
-/

public section

namespace PaperLib.MeasureTheory.Selection

open Filter Metric Set TopologicalSpace
open scoped Topology

private lemma exists_nat_inv_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, by simpa [one_div] using hn⟩

private lemma measurableSet_const_inter {Ω X : Type*} [MeasurableSpace Ω] (S T : Set X) :
    MeasurableSet {_ω : Ω | (S ∩ T).Nonempty} := by
  by_cases h : (S ∩ T).Nonempty
  · have h_eq : {_ω : Ω | (S ∩ T).Nonempty} = Set.univ := Set.eq_univ_of_forall fun _ ↦ h
    rw [h_eq]
    exact MeasurableSet.univ
  · have h_eq : {_ω : Ω | (S ∩ T).Nonempty} = ∅ := by
      ext
      simp [h]
    rw [h_eq]
    exact MeasurableSet.empty

section WeaklyAndClosedMeasurable

variable {Ω X : Type*}

/-- A multifunction $F : \Omega \to \mathcal{P}(X)$ from a measurable space into a topological
space is weakly (or Effros) measurable if for every open set $U \subseteq X$, the hitting set
$\{\omega \in \Omega \mid F(\omega) \cap U \neq \emptyset\}$ is measurable. -/
@[expose] def IsWeaklyMeasurableMultifunction [MeasurableSpace Ω] [TopologicalSpace X]
    (F : Ω → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → MeasurableSet {ω | (F ω ∩ U).Nonempty}

/-- Equivalence characterization of `IsWeaklyMeasurableMultifunction`. -/
lemma isWeaklyMeasurableMultifunction_iff [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} :
    IsWeaklyMeasurableMultifunction F ↔
      ∀ U : Set X, IsOpen U → MeasurableSet {ω | (F ω ∩ U).Nonempty} :=
  Iff.rfl

/-- For a weakly measurable multifunction `F` and an open set `U`, the hitting event
`{ω | (F ω ∩ U).Nonempty}` is measurable. -/
@[measurability]
lemma IsWeaklyMeasurableMultifunction.measurableSet_inter [MeasurableSpace Ω]
    [TopologicalSpace X] {F : Ω → Set X} (hF : IsWeaklyMeasurableMultifunction F)
    {U : Set X} (hU : IsOpen U) :
    MeasurableSet {ω | (F ω ∩ U).Nonempty} :=
  hF U hU

/-- Every constant multifunction $\omega \mapsto S$ is weakly measurable. -/
lemma isWeaklyMeasurableMultifunction_const [MeasurableSpace Ω] [TopologicalSpace X]
    (S : Set X) :
    IsWeaklyMeasurableMultifunction (fun _ : Ω ↦ S) :=
  fun U _ ↦ measurableSet_const_inter S U

/-- If $f : \Omega \to X$ is measurable into a topological space whose open sets are measurable,
then the singleton multifunction $\omega \mapsto \{f(\omega)\}$ is weakly measurable. -/
lemma isWeaklyMeasurableMultifunction_singleton [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : Ω → X} (hf : Measurable f) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ {f ω}) := by
  intro U hU
  have h_eq : {ω | ({f ω} ∩ U).Nonempty} = f ⁻¹' U := by
    ext ω
    simp
  rw [h_eq]
  exact hf hU.measurableSet

/-- The pointwise topological closure $\omega \mapsto \overline{F(\omega)}$ of a weakly measurable
multifunction is weakly measurable. -/
theorem IsWeaklyMeasurableMultifunction.closure [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsWeaklyMeasurableMultifunction F) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ _root_.closure (F ω)) := by
  intro U hU
  have h_eq : {ω | (_root_.closure (F ω) ∩ U).Nonempty} = {ω | (F ω ∩ U).Nonempty} := by
    ext ω
    exact closure_inter_open_nonempty_iff hU
  rw [h_eq]
  exact hF.measurableSet_inter hU

/-- A countable union $\omega \mapsto \bigcup_i F_i(\omega)$ of weakly measurable multifunctions is
weakly measurable. -/
theorem IsWeaklyMeasurableMultifunction.iUnion {ι : Sort*} [Countable ι]
    [MeasurableSpace Ω] [TopologicalSpace X] {F : ι → Ω → Set X}
    (hF : ∀ i, IsWeaklyMeasurableMultifunction (F i)) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ ⋃ i, F i ω) := by
  intro U hU
  have h_eq : {ω | ((⋃ i, F i ω) ∩ U).Nonempty} = ⋃ i, {ω | (F i ω ∩ U).Nonempty} := by
    ext ω
    simp [Set.iUnion_inter, Set.nonempty_iUnion]
  rw [h_eq]
  exact MeasurableSet.iUnion fun i ↦ (hF i).measurableSet_inter hU

/-- Precomposing a weakly measurable multifunction with a measurable map yields a weakly measurable
multifunction. -/
theorem IsWeaklyMeasurableMultifunction.comp_measurable {Ω' : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Ω] [TopologicalSpace X] {F : Ω → Set X}
    (hF : IsWeaklyMeasurableMultifunction F) {φ : Ω' → Ω} (hφ : Measurable φ) :
    IsWeaklyMeasurableMultifunction (fun ω' ↦ F (φ ω')) := by
  intro U hU
  have h_eq : {ω' | (F (φ ω') ∩ U).Nonempty} = φ ⁻¹' {ω | (F ω ∩ U).Nonempty} := rfl
  rw [h_eq]
  exact hφ (hF.measurableSet_inter hU)

/-- Weak measurability is monotone with respect to enlarging the $\sigma$-algebra on the domain. -/
theorem IsWeaklyMeasurableMultifunction.mono_measurableSpace {m₁ m₂ : MeasurableSpace Ω}
    [TopologicalSpace X] (hm : m₁ ≤ m₂) {F : Ω → Set X}
    (hF : @IsWeaklyMeasurableMultifunction Ω X m₁ _ F) :
    @IsWeaklyMeasurableMultifunction Ω X m₂ _ F :=
  fun U hU ↦ hm _ (hF U hU)

/-- A multifunction $F : \Omega \to \mathcal{P}(X)$ from a measurable space into a topological
space is closed-measurable if for every closed set $C \subseteq X$, the hitting set
$\{\omega \in \Omega \mid F(\omega) \cap C \neq \emptyset\}$ is measurable. -/
@[expose] def IsClosedMeasurableMultifunction [MeasurableSpace Ω] [TopologicalSpace X]
    (F : Ω → Set X) : Prop :=
  ∀ C : Set X, IsClosed C → MeasurableSet {ω | (F ω ∩ C).Nonempty}

/-- Equivalence characterization of `IsClosedMeasurableMultifunction`. -/
lemma isClosedMeasurableMultifunction_iff [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} :
    IsClosedMeasurableMultifunction F ↔
      ∀ C : Set X, IsClosed C → MeasurableSet {ω | (F ω ∩ C).Nonempty} :=
  Iff.rfl

/-- For a closed-measurable multifunction `F` and a closed set `C`, the hitting event
`{ω | (F ω ∩ C).Nonempty}` is measurable. -/
@[measurability]
lemma IsClosedMeasurableMultifunction.measurableSet_inter [MeasurableSpace Ω]
    [TopologicalSpace X] {F : Ω → Set X} (hF : IsClosedMeasurableMultifunction F)
    {C : Set X} (hC : IsClosed C) :
    MeasurableSet {ω | (F ω ∩ C).Nonempty} :=
  hF C hC

/-- Every constant multifunction $\omega \mapsto S$ is closed-measurable. -/
lemma isClosedMeasurableMultifunction_const [MeasurableSpace Ω] [TopologicalSpace X]
    (S : Set X) :
    IsClosedMeasurableMultifunction (fun _ : Ω ↦ S) :=
  fun C _ ↦ measurableSet_const_inter S C

/-- If $f : \Omega \to X$ is measurable into a topological space whose open sets are measurable,
then the singleton multifunction $\omega \mapsto \{f(\omega)\}$ is closed-measurable. -/
lemma isClosedMeasurableMultifunction_singleton [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : Ω → X} (hf : Measurable f) :
    IsClosedMeasurableMultifunction (fun ω ↦ {f ω}) := by
  intro C hC
  have h_eq : {ω | ({f ω} ∩ C).Nonempty} = f ⁻¹' C := by
    ext
    simp
  rw [h_eq]
  exact hf hC.measurableSet

/-- Precomposing a closed-measurable multifunction with a measurable map yields a closed-measurable
multifunction. -/
theorem IsClosedMeasurableMultifunction.comp_measurable {Ω' : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Ω] [TopologicalSpace X] {F : Ω → Set X}
    (hF : IsClosedMeasurableMultifunction F) {φ : Ω' → Ω} (hφ : Measurable φ) :
    IsClosedMeasurableMultifunction (fun ω' ↦ F (φ ω')) :=
  fun _ hC ↦ hφ (hF.measurableSet_inter hC)

/-- Closed measurability is monotone with respect to enlarging the $\sigma$-algebra on the
domain. -/
theorem IsClosedMeasurableMultifunction.mono_measurableSpace {m₁ m₂ : MeasurableSpace Ω}
    [TopologicalSpace X] (hm : m₁ ≤ m₂) {F : Ω → Set X}
    (hF : @IsClosedMeasurableMultifunction Ω X m₁ _ F) :
    @IsClosedMeasurableMultifunction Ω X m₂ _ F :=
  fun C hC ↦ hm _ (hF C hC)

/-- In any pseudo-metric space, every open set is an $F_\sigma$ set, so every closed-measurable
multifunction is weakly measurable. -/
theorem IsClosedMeasurableMultifunction.isWeaklyMeasurable [MeasurableSpace Ω]
    [PseudoMetricSpace X] {F : Ω → Set X} (hF : IsClosedMeasurableMultifunction F) :
    IsWeaklyMeasurableMultifunction F := by
  intro U hU
  rcases Set.eq_empty_or_nonempty Uᶜ with hUc | hUc_ne
  · have h_univ : U = Set.univ := compl_empty_iff.mp hUc
    rw [h_univ]
    exact hF.measurableSet_inter isClosed_univ
  · let C : ℕ → Set X := fun n ↦ {x : X | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x Uᶜ}
    have hC_closed : ∀ n : ℕ, IsClosed (C n) := fun n ↦
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hU_eq : U = ⋃ n : ℕ, C n := by
      ext x
      simp only [mem_iUnion, C, mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨ε, hε, h_ball⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨n, hn⟩ := exists_nat_inv_add_one_lt hε
        refine ⟨n, le_trans hn.le ((Metric.le_infDist hUc_ne).mpr fun y hy ↦ ?_)⟩
        by_contra hlt
        exact hy (h_ball (mem_ball.mpr (by simpa [dist_comm] using not_le.mp hlt)))
      · rintro ⟨n, hn⟩
        by_contra hx
        have h_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have h_zero : Metric.infDist x Uᶜ = 0 :=
          le_antisymm (by simpa using Metric.infDist_le_dist_of_mem (x := x) (Set.mem_compl hx))
            Metric.infDist_nonneg
        linarith
    have h_eq : {ω | (F ω ∩ U).Nonempty} = ⋃ n : ℕ, {ω | (F ω ∩ C n).Nonempty} := by
      ext ω
      conv_lhs => rw [hU_eq]
      simp [Set.inter_iUnion, Set.nonempty_iUnion]
    rw [h_eq]
    exact MeasurableSet.iUnion fun n ↦ hF.measurableSet_inter (hC_closed n)

end WeaklyAndClosedMeasurable

section DistanceAndBallCharacterizations

private lemma open_eq_iUnion_dense_rat_balls {X : Type*} [MetricSpace X]
    {d : ℕ → X} (hd : DenseRange d) {U : Set X} (hU : IsOpen U) :
    U = ⋃ p : {q : ℕ × ℚ // (0 : ℚ) < q.2 ∧ Metric.ball (d q.1) (q.2 : ℝ) ⊆ U},
      Metric.ball (d p.1.1) (p.1.2 : ℝ) := by
  ext z
  simp only [mem_iUnion, Subtype.exists, mem_ball]
  constructor
  · intro hz
    obtain ⟨ε, hε, h_sub⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨r, hr_pos, hr_lt⟩ := exists_rat_btwn (half_pos hε)
    have hr_q : (0 : ℚ) < r := Rat.cast_pos.mp hr_pos
    obtain ⟨k, hk⟩ := hd.exists_dist_lt z hr_pos
    have h_ball_sub : Metric.ball (d k) (r : ℝ) ⊆ U := by
      intro w hw
      apply h_sub
      rw [mem_ball] at hw ⊢
      have h_tri : dist w z ≤ dist w (d k) + dist (d k) z := dist_triangle _ _ _
      rw [dist_comm z (d k)] at hk
      linarith
    refine ⟨(k, r), ⟨hr_q, h_ball_sub⟩, ?_⟩
    simpa [dist_comm] using hk
  · rintro ⟨q, ⟨_, hq⟩, hz⟩
    exact hq hz

private lemma preimage_infDist_Iio {Ω X : Type*} [PseudoMetricSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (x : X) (r : ℝ) :
    (fun ω ↦ Metric.infDist x (F ω)) ⁻¹' Set.Iio r = {ω | (F ω ∩ Metric.ball x r).Nonempty} := by
  ext ω
  simp only [mem_preimage, mem_Iio, mem_ofPred_eq, Metric.infDist_lt_iff (h_ne ω)]
  constructor <;> rintro ⟨y, hyF, hy⟩ <;> exact ⟨y, hyF, by simpa [mem_ball, dist_comm] using hy⟩

/-- In a metric space with a dense sequence $d : \mathbb{N} \to X$, a multifunction
$F : \Omega \to \mathcal{P}(X)$ is weakly measurable if and only if every hitting event
$\{\omega \mid F(\omega) \cap B(d_k, r) \neq \emptyset\}$ for $k \in \mathbb{N}$ and positive
rational radius $r \in \mathbb{Q}_{>0}$ is measurable. -/
theorem isWeaklyMeasurableMultifunction_iff_measurable_ball_hit
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] {d : ℕ → X} (hd : DenseRange d)
    {F : Ω → Set X} :
    IsWeaklyMeasurableMultifunction F ↔
      ∀ (k : ℕ) (r : ℚ), (0 : ℚ) < r →
        MeasurableSet {ω | (F ω ∩ Metric.ball (d k) (r : ℝ)).Nonempty} := by
  constructor
  · intro hF k r _
    exact hF.measurableSet_inter Metric.isOpen_ball
  · intro h_ball U hU
    let I := {q : ℕ × ℚ // (0 : ℚ) < q.2 ∧ Metric.ball (d q.1) (q.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ p : I, Metric.ball (d p.1.1) (p.1.2 : ℝ) :=
      open_eq_iUnion_dense_rat_balls hd hU
    have h_eq : {ω | (F ω ∩ U).Nonempty} =
        ⋃ p : I, {ω | (F ω ∩ Metric.ball (d p.1.1) (p.1.2 : ℝ)).Nonempty} := by
      ext ω
      conv_lhs => rw [hU_eq]
      simp [Set.inter_iUnion, Set.nonempty_iUnion]
    rw [h_eq]
    exact MeasurableSet.iUnion fun p ↦ h_ball p.1.1 p.1.2 p.2.1

/-- For a nonempty-valued multifunction $F : \Omega \to \mathcal{P}(X)$ into a separable metric
space $X$, weak measurability is equivalent to measurability of the distance functions
$\omega \mapsto \mathrm{dist}(x, F(\omega))$ for every $x \in X$. -/
theorem isWeaklyMeasurableMultifunction_iff_measurable_infDist
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) :
    IsWeaklyMeasurableMultifunction F ↔ ∀ x : X, Measurable (fun ω ↦ Metric.infDist x (F ω)) := by
  constructor
  · intro hF x
    refine measurable_of_Iio fun r ↦ ?_
    rw [preimage_infDist_Iio h_ne x r]
    exact hF.measurableSet_inter Metric.isOpen_ball
  · intro h_dist
    rcases isEmpty_or_nonempty X with _ | _
    · intro U _
      have h_eq : {ω | (F ω ∩ U).Nonempty} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨y, _⟩ ↦ isEmptyElim y
      rw [h_eq]
      exact MeasurableSet.empty
    · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
      refine (isWeaklyMeasurableMultifunction_iff_measurable_ball_hit hd).mpr fun k r _ ↦ ?_
      rw [← preimage_infDist_Iio h_ne (d k) (r : ℝ)]
      exact h_dist (d k) measurableSet_Iio

end DistanceAndBallCharacterizations

section KuratowskiRyllNardzewski

section LexicographicBallRefinement

private lemma exists_ball_zero {X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {A : Set X} (h_ne : A.Nonempty) :
    ∃ k : ℕ, (A ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)).Nonempty := by
  obtain ⟨z, hz⟩ := h_ne
  obtain ⟨k, hk⟩ := hd.exists_dist_lt z (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 0)
  exact ⟨k, z, hz, by simpa [mem_ball, dist_comm] using hk⟩

private lemma exists_ball_step {X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {A : Set X} {c : X} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h_ne : (A ∩ Metric.ball c r₂).Nonempty) :
    ∃ k : ℕ, (A ∩ (Metric.ball (d k) r₁ ∩ Metric.ball c r₂)).Nonempty := by
  obtain ⟨z, hzA, hzc⟩ := h_ne
  obtain ⟨k, hk⟩ := hd.exists_dist_lt z hr₁
  exact ⟨k, z, hzA, by simpa [mem_ball, dist_comm] using hk, hzc⟩

private noncomputable def krnData {Ω X : Type*} [MetricSpace X] (d : ℕ → X) (hd : DenseRange d)
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) :
    (n : ℕ) → (ω : Ω) → { k : ℕ // (F ω ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ n)).Nonempty }
  | 0, ω => by
      classical
      let h_ex := exists_ball_zero d hd (h_ne ω)
      exact ⟨Nat.find h_ex, Nat.find_spec h_ex⟩
  | n + 1, ω => by
      classical
      let prev := krnData d hd h_ne n ω
      let h_step := exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (n + 1)) (by positivity) prev.2
      exact ⟨Nat.find h_step,
        (Nat.find_spec h_step).mono (Set.inter_subset_inter_right _ Set.inter_subset_left)⟩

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
      Metric.ball (d (krnIndex d hd h_ne n ω)) ((1 / 2 : ℝ) ^ n))).Nonempty := by
  classical
  exact Nat.find_spec
    (exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      (krnData d hd h_ne n ω).2)

private lemma measurable_krnIndex {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    (d : ℕ → X) (hd : DenseRange d) {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_meas : IsWeaklyMeasurableMultifunction F) (n : ℕ) :
    Measurable (krnIndex d hd h_ne n) := by
  classical
  induction n with
  | zero =>
    change Measurable fun ω ↦ Nat.find (exists_ball_zero d hd (h_ne ω))
    refine measurable_find (fun ω ↦ exists_ball_zero d hd (h_ne ω)) fun k ↦ ?_
    exact h_meas.measurableSet_inter Metric.isOpen_ball
  | succ m ih =>
    change Measurable fun ω ↦
      Nat.find (exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (m + 1)) (by positivity)
        (krnData d hd h_ne m ω).2)
    refine measurable_find
      (fun ω ↦ exists_ball_step d hd (r₁ := (1 / 2 : ℝ) ^ (m + 1)) (by positivity)
        (krnData d hd h_ne m ω).2)
      fun k ↦ ?_
    have h_eq :
        {ω | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
          Metric.ball (d (krnIndex d hd h_ne m ω)) ((1 / 2 : ℝ) ^ m))).Nonempty} =
        ⋃ j : ℕ, (krnIndex d hd h_ne m ⁻¹' {j}) ∩
          {ω | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
            Metric.ball (d j) ((1 / 2 : ℝ) ^ m))).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact ⟨krnIndex d hd h_ne m ω, rfl, h⟩
      · rintro ⟨j, rfl, h⟩
        exact h
    change MeasurableSet
      {ω | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
        Metric.ball (d (krnIndex d hd h_ne m ω)) ((1 / 2 : ℝ) ^ m))).Nonempty}
    rw [h_eq]
    refine MeasurableSet.iUnion fun j ↦ (ih (MeasurableSet.singleton j)).inter ?_
    exact h_meas.measurableSet_inter (Metric.isOpen_ball.inter Metric.isOpen_ball)

end LexicographicBallRefinement

/-- **Kuratowski–Ryll-Nardzewski Cauchy approximation sequence**: on a complete separable metric
Borel space $X$, any nonempty closed-valued weakly measurable multifunction
$F : \Omega \to \mathcal{P}(X)$ admits an explicit sequence of measurable approximate selectors
$f_n : \Omega \to X$ (built via lexicographic `Nat.find` selection on $2^{-n}$-balls around a
countable dense sequence) and a measurable limit $g : \Omega \to X$ satisfying
$\mathrm{dist}(f_n(\omega), F(\omega)) < 2^{-n}$,
$d(f_{n+1}(\omega), f_n(\omega)) < 2 \cdot 2^{-n}$, $f_n(\omega) \to g(\omega)$, and
$g(\omega) \in F(\omega)$ for every $n \in \mathbb{N}$ and $\omega \in \Omega$. -/
theorem kuratowskiRyllNardzewski_cauchy_sequence {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsWeaklyMeasurableMultifunction F) :
    ∃ (f : ℕ → Ω → X) (g : Ω → X),
      (∀ n, Measurable (f n)) ∧
      (∀ n ω, Metric.infDist (f n ω) (F ω) < (1 / 2 : ℝ) ^ n) ∧
      (∀ n ω, dist (f (n + 1) ω) (f n ω) < 2 * (1 / 2 : ℝ) ^ n) ∧
      (∀ ω, Filter.Tendsto (fun n ↦ f n ω) Filter.atTop (nhds (g ω))) ∧
      Measurable g ∧ ∀ ω, g ω ∈ F ω := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact ⟨fun _ ↦ isEmptyElim, isEmptyElim, fun _ ↦ measurable_of_empty _,
      fun _ ω ↦ isEmptyElim ω, fun _ ω ↦ isEmptyElim ω, fun ω ↦ isEmptyElim ω,
      measurable_of_empty _, fun ω ↦ isEmptyElim ω⟩
  · -- Step 1: Build the measurable $2^{-n}$-ball approximate selectors from a dense sequence.
    have : Nonempty X := (h_ne ω₀).nonempty
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    let f : ℕ → Ω → X := fun n ω ↦ d (krnIndex d hd h_ne n ω)
    have hf_meas : ∀ n, Measurable (f n) := fun n ↦
      (measurable_of_countable d).comp (measurable_krnIndex d hd h_ne h_meas n)
    have hf_ball : ∀ n ω, (F ω ∩ Metric.ball (f n ω) ((1 / 2 : ℝ) ^ n)).Nonempty :=
      fun n ω ↦ krnIndex_ball_nonempty d hd h_ne n ω
    have hf_infDist : ∀ n ω, Metric.infDist (f n ω) (F ω) < (1 / 2 : ℝ) ^ n := by
      intro n ω
      obtain ⟨y, hyF, hyB⟩ := hf_ball n ω
      rw [Metric.infDist_lt_iff (h_ne ω)]
      exact ⟨y, hyF, by simpa [mem_ball, dist_comm] using hyB⟩
    -- Step 2: Establish the geometric step bound and pass to the measurable limit map `g`.
    have hf_step : ∀ n ω, dist (f (n + 1) ω) (f n ω) < 2 * (1 / 2 : ℝ) ^ n := by
      intro n ω
      obtain ⟨z, _, hz₁, hz₀⟩ := krnIndex_step_inter_nonempty d hd h_ne n ω
      rw [mem_ball] at hz₁ hz₀
      have h_tri : dist (f (n + 1) ω) (f n ω) ≤ dist (f (n + 1) ω) z + dist z (f n ω) :=
        dist_triangle _ _ _
      rw [dist_comm (f (n + 1) ω) z] at h_tri
      have h_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have h_pow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
      linarith
    have h_cauchy : ∀ ω, CauchySeq (fun n ↦ f n ω) := by
      intro ω
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 2 (by norm_num) fun n ↦ ?_
      have h_lt := hf_step n ω
      rw [dist_comm] at h_lt
      exact h_lt.le
    let g : Ω → X := fun ω ↦ Classical.choose (cauchySeq_tendsto_of_complete (h_cauchy ω))
    have hg_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ f n ω) Filter.atTop (nhds (g ω)) :=
      fun ω ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (h_cauchy ω))
    have hg_meas : Measurable g :=
      measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hg_tendsto)
    -- Step 3: Show `g ω ∈ F ω` using closedness of `F ω` and proximity to `f n ω`.
    have hg_mem : ∀ ω, g ω ∈ F ω := by
      intro ω
      let z : ℕ → X := fun n ↦ (hf_ball n ω).choose
      have hz_mem : ∀ n, z n ∈ F ω := fun n ↦ (hf_ball n ω).choose_spec.1
      have hz_ball : ∀ n, dist (z n) (f n ω) < (1 / 2 : ℝ) ^ n := fun n ↦ by
        simpa [z, mem_ball] using (hf_ball n ω).choose_spec.2
      have hz_tendsto : Filter.Tendsto z Filter.atTop (nhds (g ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg_tendsto ω) (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have h1 : dist (f n ω) (g ω) < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
        have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₂ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
        have h3 : dist (z n) (f n ω) < ε / 2 := lt_of_lt_of_le (hz_ball n) (le_trans h2 hN₂.le)
        have h_tri : dist (z n) (g ω) ≤ dist (z n) (f n ω) + dist (f n ω) (g ω) :=
          dist_triangle _ _ _
        linarith
      exact (h_closed ω).mem_of_tendsto hz_tendsto (Filter.Eventually.of_forall hz_mem)
    exact ⟨f, g, hf_meas, hf_infDist, hf_step, hg_tendsto, hg_meas, hg_mem⟩

end KuratowskiRyllNardzewski

section CastaingRepresentation

/-- A sequence $s : \mathbb{N} \to \Omega \to X$ is a Castaing sequence (dense countable
measurable representation) of $F : \Omega \to \mathcal{P}(X)$ if each $s_n$ is a measurable
selector of $F$ and $F(\omega) = \overline{\{s_n(\omega) \mid n \in \mathbb{N}\}}$ for every
$\omega \in \Omega$. -/
@[expose] def IsCastaingSequence {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] (F : Ω → Set X) (s : ℕ → Ω → X) : Prop :=
  (∀ n, Measurable (s n)) ∧ (∀ n ω, s n ω ∈ F ω) ∧
    ∀ ω, F ω = closure (Set.range (fun n ↦ s n ω))

/-- Equivalence characterization of `IsCastaingSequence`. -/
lemma isCastaingSequence_iff {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X} :
    IsCastaingSequence F s ↔
      (∀ n, Measurable (s n)) ∧ (∀ n ω, s n ω ∈ F ω) ∧
        ∀ ω, F ω = closure (Set.range (fun n ↦ s n ω)) :=
  Iff.rfl

/-- Each map in a Castaing sequence is measurable. -/
lemma IsCastaingSequence.measurable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X} (hs : IsCastaingSequence F s)
    (n : ℕ) :
    Measurable (s n) :=
  hs.1 n

/-- Every map in a Castaing sequence takes values inside `F ω`. -/
lemma IsCastaingSequence.mem {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X} (hs : IsCastaingSequence F s)
    (n : ℕ) (ω : Ω) :
    s n ω ∈ F ω :=
  hs.2.1 n ω

/-- The closure of the pointwise range of a Castaing sequence recovers `F ω`. -/
lemma IsCastaingSequence.eq_closure_range {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] {F : Ω → Set X} {s : ℕ → Ω → X}
    (hs : IsCastaingSequence F s) (ω : Ω) :
    F ω = closure (Set.range (fun n ↦ s n ω)) :=
  hs.2.2 ω

/-- Any multifunction admitting a Castaing sequence into a space with measurable open sets is
weakly measurable. -/
theorem IsCastaingSequence.isWeaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {F : Ω → Set X} {s : ℕ → Ω → X} (hs : IsCastaingSequence F s) :
    IsWeaklyMeasurableMultifunction F := by
  intro U hU
  have h_eq : {ω | (F ω ∩ U).Nonempty} = ⋃ n : ℕ, (s n) ⁻¹' U := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [hs.eq_closure_range ω, closure_inter_open_nonempty_iff hU]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨s n ω, ⟨n, rfl⟩, hn⟩⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun n ↦ (hs.measurable n) hU.measurableSet

private lemma isWeaklyMeasurableMultifunction_localized_closure {Ω X : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] {F : Ω → Set X}
    (h_meas : IsWeaklyMeasurableMultifunction F) {B : Set X} (hB : IsOpen B)
    [∀ ω, Decidable (F ω ∩ B).Nonempty] :
    IsWeaklyMeasurableMultifunction
      (fun ω ↦ if (F ω ∩ B).Nonempty then _root_.closure (F ω ∩ B) else F ω) := by
  intro U hU
  let E : Set Ω := {ω | (F ω ∩ B).Nonempty}
  have hE : MeasurableSet E := h_meas.measurableSet_inter hB
  have h_eq : {ω | ((if (F ω ∩ B).Nonempty then _root_.closure (F ω ∩ B) else F ω) ∩ U).Nonempty} =
      (E ∩ {ω | (F ω ∩ (B ∩ U)).Nonempty}) ∪ (Eᶜ ∩ {ω | (F ω ∩ U).Nonempty}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, E]
    by_cases hω : (F ω ∩ B).Nonempty
    · simp only [hω, ↓reduceIte, closure_inter_open_nonempty_iff hU, Set.inter_assoc,
        true_and, not_true_eq_false, false_and, or_false]
    · simp only [hω, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  rw [h_eq]
  exact (hE.inter (h_meas.measurableSet_inter (hB.inter hU))).union
    (hE.compl.inter (h_meas.measurableSet_inter hU))

/-- **Castaing's dense countable representation theorem**: for a nonempty closed-valued
multifunction $F : \Omega \to \mathcal{P}(X)$ into a Polish Borel space $X$, weak measurability is
equivalent to the existence of a countable sequence of measurable selectors whose pointwise range
is dense in $F(\omega)$ for every $\omega \in \Omega$. -/
theorem castaingRepresentation_iff_weaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω)) :
    IsWeaklyMeasurableMultifunction F ↔
      ∃ s : ℕ → Ω → X, (∀ n, Measurable (s n)) ∧ (∀ n ω, s n ω ∈ F ω) ∧
        ∀ ω, F ω = closure (Set.range (fun n ↦ s n ω)) := by
  classical
  constructor
  · intro hF
    rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
    · exact ⟨fun _ ↦ isEmptyElim, fun _ ↦ measurable_of_empty _,
        fun _ ω ↦ isEmptyElim ω, fun ω ↦ isEmptyElim ω⟩
    · -- Step 1: Select measurable points `t p` from localized closures on a dense ball family.
      let := TopologicalSpace.upgradeIsCompletelyMetrizable X
      have : Nonempty X := (h_ne ω₀).nonempty
      obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
      let B : ℕ × ℕ → Set X := fun p ↦ Metric.ball (d p.1) (((p.2 : ℝ) + 1)⁻¹)
      let G : ℕ × ℕ → Ω → Set X :=
        fun p ω ↦ if (F ω ∩ B p).Nonempty then _root_.closure (F ω ∩ B p) else F ω
      have hG_sub : ∀ p ω, G p ω ⊆ F ω := by
        intro p ω x hmem
        dsimp only [G] at hmem
        split_ifs at hmem with hω
        · exact ((h_closed ω).closure_subset_iff.mpr Set.inter_subset_left) hmem
        · exact hmem
      have hG_exists : ∀ p : ℕ × ℕ, ∃ t : Ω → X, Measurable t ∧ ∀ ω, t ω ∈ G p ω := by
        intro p
        refine TauCeti.exists_measurable_forall_mem (M := G p) ?_ ?_ ?_
        · intro ω
          by_cases hω : (F ω ∩ B p).Nonempty
          · simp [G, hω]
          · simpa [G, hω] using h_closed ω
        · intro ω
          by_cases hω : (F ω ∩ B p).Nonempty
          · simp [G, hω]
          · simpa [G, hω] using h_ne ω
        · exact isWeaklyMeasurableMultifunction_localized_closure hF Metric.isOpen_ball
      choose t ht_meas ht_mem using hG_exists
      -- Step 2: Reindex via Cantor unpairing and verify pointwise density in `F ω`.
      let s : ℕ → Ω → X := fun n ω ↦ t (Nat.unpair n) ω
      refine ⟨s, fun n ↦ ht_meas (Nat.unpair n), fun n ω ↦ hG_sub _ ω (ht_mem _ ω), fun ω ↦ ?_⟩
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        rw [Metric.mem_closure_range_iff]
        intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_inv_add_one_lt (half_pos hε)
        have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        obtain ⟨k, hk⟩ := hd.exists_dist_lt x hm_pos
        have hxB : x ∈ F ω ∩ B (k, m) :=
          ⟨hx, by simpa [B, mem_ball, dist_comm] using hk⟩
        have h_hit : (F ω ∩ B (k, m)).Nonempty := ⟨x, hxB⟩
        have ht_cl : t (k, m) ω ∈ _root_.closure (F ω ∩ B (k, m)) := by
          have hmem := ht_mem (k, m) ω
          simpa [G, h_hit] using hmem
        have h_sub_cb : _root_.closure (F ω ∩ B (k, m)) ⊆
            Metric.closedBall (d k) (((m : ℝ) + 1)⁻¹) :=
          Metric.isClosed_closedBall.closure_subset_iff.mpr
            (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
        have ht_dist : dist (t (k, m) ω) (d k) ≤ ((m : ℝ) + 1)⁻¹ :=
          Metric.mem_closedBall.mp (h_sub_cb ht_cl)
        refine ⟨Nat.pair k m, ?_⟩
        have hs_eq : s (Nat.pair k m) ω = t (k, m) ω := by
          simp [s, Nat.unpair_pair]
        rw [hs_eq]
        have h_tri : dist x (t (k, m) ω) ≤ dist x (d k) + dist (d k) (t (k, m) ω) :=
          dist_triangle _ _ _
        rw [dist_comm (d k) (t (k, m) ω)] at h_tri
        linarith
      · refine (h_closed ω).closure_subset_iff.mpr ?_
        rintro _ ⟨n, rfl⟩
        exact hG_sub _ ω (ht_mem (Nat.unpair n) ω)
  · rintro ⟨s, hs_meas, hs_mem, hs_dense⟩
    exact IsCastaingSequence.isWeaklyMeasurable ⟨hs_meas, hs_mem, hs_dense⟩

/-- Equivalent formulation of Castaing's representation theorem in terms of `IsCastaingSequence`. -/
theorem castaingRepresentation_iff_exists_isCastaingSequence {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω)) :
    IsWeaklyMeasurableMultifunction F ↔ ∃ s : ℕ → Ω → X, IsCastaingSequence F s :=
  castaingRepresentation_iff_weaklyMeasurable h_ne h_closed

/-- If $F : \Omega \to \mathcal{P}(X)$ is a nonempty closed-valued weakly measurable multifunction
into a Polish Borel space $X$, then its graph $\{(\omega, x) \in \Omega \times X \mid
x \in F(\omega)\}$ is measurable in the product $\sigma$-algebra on $\Omega \times X$. -/
theorem measurableSet_graph_of_weaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω))
    (h_meas : IsWeaklyMeasurableMultifunction F) :
    MeasurableSet {p : Ω × X | p.2 ∈ F p.1} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨s, hs⟩ :=
    (castaingRepresentation_iff_exists_isCastaingSequence h_ne h_closed).mp h_meas
  have h_eq : {p : Ω × X | p.2 ∈ F p.1} =
      ⋂ m : ℕ, ⋃ n : ℕ,
        (fun p : Ω × X ↦ dist p.2 (s n p.1)) ⁻¹' Set.Iio (((m : ℝ) + 1)⁻¹) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, mem_Iio]
    rw [hs.eq_closure_range p.1, Metric.mem_closure_range_iff]
    constructor
    · intro h m
      exact h (((m : ℝ) + 1)⁻¹) (by positivity)
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_inv_add_one_lt hε
      obtain ⟨n, hn⟩ := h m
      exact ⟨n, lt_trans hn hm⟩
  rw [h_eq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ ?_
  have h_dist : Measurable (fun p : Ω × X ↦ dist p.2 (s n p.1)) :=
    measurable_snd.dist ((hs.measurable n).comp measurable_fst)
  exact h_dist measurableSet_Iio

end CastaingRepresentation

section CaratheodoryAndFilippov

/-- A map $g : \Omega \to U \to Y$ is a Carathéodory map if $g(\cdot, u)$ is measurable for every
$u \in U$ and $g(\omega, \cdot)$ is continuous for every $\omega \in \Omega$. -/
@[expose] def IsCaratheodoryMap {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] (g : Ω → U → Y) : Prop :=
  (∀ u : U, Measurable (fun ω ↦ g ω u)) ∧ (∀ ω : Ω, Continuous (g ω))

/-- Equivalence characterization of `IsCaratheodoryMap`. -/
lemma isCaratheodoryMap_iff {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → U → Y} :
    IsCaratheodoryMap g ↔
      (∀ u : U, Measurable (fun ω ↦ g ω u)) ∧ (∀ ω : Ω, Continuous (g ω)) :=
  Iff.rfl

/-- A Carathéodory map is measurable in its first argument for every fixed second argument. -/
lemma IsCaratheodoryMap.measurable {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → U → Y} (hg : IsCaratheodoryMap g)
    (u : U) :
    Measurable (fun ω ↦ g ω u) :=
  hg.1 u

/-- A Carathéodory map is continuous in its second argument for every fixed first argument. -/
lemma IsCaratheodoryMap.continuous {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → U → Y} (hg : IsCaratheodoryMap g)
    (ω : Ω) :
    Continuous (g ω) :=
  hg.2 ω

/-- **Carathéodory superposition measurability**: if $g : \Omega \to U \to Y$ is a Carathéodory
map from a separable pseudo-metrizable Borel space $U$ into a pseudo-metrizable Borel space $Y$,
and $u : \Omega \to U$ is measurable, then $\omega \mapsto g(\omega, u(\omega))$ is measurable. -/
theorem measurable_caratheodory_comp {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [SeparableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : Ω → U → Y} (hg : IsCaratheodoryMap g) {u : Ω → U} (hu : Measurable u) :
    Measurable (fun ω ↦ g ω (u ω)) := by
  classical
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact measurable_of_empty _
  · -- Step 1: Approximate `u` by measurable countable-valued maps along a dense sequence `d`.
    have : Nonempty U := ⟨u ω₀⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq U
    have h_ex : ∀ (n : ℕ) (ω : Ω), ∃ k : ℕ, dist (u ω) (d k) < ((n : ℝ) + 1)⁻¹ := fun n ω ↦
      hd.exists_dist_lt (u ω) (by positivity)
    let idx : ℕ → Ω → ℕ := fun n ω ↦ Nat.find (h_ex n ω)
    have h_idx_meas : ∀ n : ℕ, Measurable (idx n) := by
      intro n
      refine measurable_find (h_ex n) fun k ↦ ?_
      have h_eq : {ω | dist (u ω) (d k) < ((n : ℝ) + 1)⁻¹} =
          u ⁻¹' Metric.ball (d k) (((n : ℝ) + 1)⁻¹) := by
        ext ω
        simp [Metric.mem_ball]
      rw [h_eq]
      exact hu Metric.isOpen_ball.measurableSet
    -- Step 2: Check measurability of each composition `ω ↦ g ω (uSeq n ω)`.
    let uSeq : ℕ → Ω → U := fun n ω ↦ d (idx n ω)
    have h_approx_meas : ∀ n : ℕ, Measurable (fun ω ↦ g ω (uSeq n ω)) := by
      intro n A hA
      have h_eq : (fun ω ↦ g ω (uSeq n ω)) ⁻¹' A =
          ⋃ k : ℕ, (idx n ⁻¹' {k}) ∩ ((fun ω ↦ g ω (d k)) ⁻¹' A) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, uSeq]
        constructor
        · intro h
          exact ⟨idx n ω, rfl, h⟩
        · rintro ⟨k, hk, h⟩
          simpa [hk] using h
      rw [h_eq]
      exact MeasurableSet.iUnion fun k ↦
        (h_idx_meas n (MeasurableSet.singleton k)).inter ((hg.measurable (d k)) hA)
    -- Step 3: Pass to the pointwise limit using continuity of `g ω`.
    have h_tendsto : ∀ ω : Ω,
        Filter.Tendsto (fun n ↦ g ω (uSeq n ω)) Filter.atTop (nhds (g ω (u ω))) := by
      intro ω
      have hu_tendsto : Filter.Tendsto (fun n ↦ uSeq n ω) Filter.atTop (nhds (u ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_inv_add_one_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have h_spec : dist (u ω) (d (idx n ω)) < ((n : ℝ) + 1)⁻¹ := Nat.find_spec (h_ex n ω)
        have h_le : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
          gcongr
        rw [dist_comm]
        exact lt_trans h_spec (lt_of_le_of_lt h_le hN)
      exact (hg.continuous ω).continuousAt.tendsto.comp hu_tendsto
    exact measurable_of_tendsto_metrizable h_approx_meas (tendsto_pi_nhds.mpr h_tendsto)

private lemma open_eq_iUnion_dense_closedBalls {U : Type*} [MetricSpace U]
    (d : ℕ → U) (hd : DenseRange d) {V : Set U} (hV : IsOpen V) :
    V = ⋃ p : {q : ℕ × ℕ // Metric.closedBall (d q.1) (((q.2 : ℝ) + 1)⁻¹) ⊆ V},
      Metric.closedBall (d p.1.1) (((p.1.2 : ℝ) + 1)⁻¹) := by
  ext z
  simp only [mem_iUnion, Subtype.exists, mem_closedBall]
  constructor
  · intro hz
    obtain ⟨ε, hε, h_sub⟩ := Metric.isOpen_iff.mp hV z hz
    obtain ⟨m, hm⟩ := exists_nat_inv_add_one_lt (half_pos hε)
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨k, hk⟩ := hd.exists_dist_lt z hm_pos
    have h_cball_sub : Metric.closedBall (d k) (((m : ℝ) + 1)⁻¹) ⊆ V := by
      intro w hw
      apply h_sub
      rw [mem_ball]
      rw [mem_closedBall] at hw
      have h_tri : dist w z ≤ dist w (d k) + dist (d k) z := dist_triangle _ _ _
      rw [dist_comm z (d k)] at hk
      linarith
    refine ⟨(k, m), h_cball_sub, ?_⟩
    simpa [dist_comm] using hk.le
  · rintro ⟨q, hq, hz⟩
    exact hq hz

private lemma compact_fiber_inter_closed_iff {Ω U Y : Type*} [MeasurableSpace Ω]
    [MetricSpace U] [MeasurableSpace U] [MetricSpace Y] [MeasurableSpace Y]
    {F : Ω → Set U} (hF_compact : ∀ ω, IsCompact (F ω))
    {g : Ω → U → Y} (hg : IsCaratheodoryMap g) {y : Ω → Y}
    {s : ℕ → Ω → U} (hs : IsCastaingSequence F s)
    {K : Set U} (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (ω : Ω) :
    ({u ∈ F ω | g ω u = y ω} ∩ K).Nonempty ↔
      ∀ n : ℕ, ∃ k : ℕ, Metric.infDist (s k ω) K < ((n : ℝ) + 1)⁻¹ ∧
        dist (g ω (s k ω)) (y ω) < ((n : ℝ) + 1)⁻¹ := by
  constructor
  · rintro ⟨u, ⟨huF, hug⟩, huK⟩ n
    have hr : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuous_iff.mp (hg.continuous ω) u (((n : ℝ) + 1)⁻¹) hr
    have hη : (0 : ℝ) < min (((n : ℝ) + 1)⁻¹) δ := lt_min hr hδ
    have hu_cl : u ∈ closure (Set.range (fun k ↦ s k ω)) := by
      rw [← hs.eq_closure_range ω]
      exact huF
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp hu_cl (min (((n : ℝ) + 1)⁻¹) δ) hη
    refine ⟨k, ?_, ?_⟩
    · have h_inf : Metric.infDist (s k ω) K ≤ dist (s k ω) u :=
        Metric.infDist_le_dist_of_mem huK
      rw [dist_comm] at h_inf
      exact lt_of_le_of_lt h_inf (lt_of_lt_of_le hk (min_le_left _ _))
    · rw [← hug]
      exact hδ_cont (s k ω) (by rw [dist_comm]; exact lt_of_lt_of_le hk (min_le_right _ _))
  · intro h_approx
    choose k hk_inf hk_dist using h_approx
    let uSeq : ℕ → U := fun n ↦ s (k n) ω
    have huSeq_mem : ∀ n, uSeq n ∈ F ω := fun n ↦ hs.mem (k n) ω
    obtain ⟨u, huF, φ, hφ_mono, hu_tendsto⟩ := (hF_compact ω).isSeqCompact huSeq_mem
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
        ((hg.continuous ω).continuousAt.tendsto.comp hu_tendsto).dist tendsto_const_nhds
      refine tendsto_nhds_unique h_dist_tendsto ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_tendsto
        (fun _ ↦ dist_nonneg) (fun m ↦ (hk_dist (φ m)).le)
    exact ⟨u, ⟨huF, dist_eq_zero.mp h_dist_zero⟩, huK⟩

/-- **Filippov fiber measurability lemma**: for a nonempty compact-valued weakly measurable
multifunction $F : \Omega \to \mathcal{P}(U)$ into a Polish Borel space $U$, a Carathéodory map
$g : \Omega \to U \to Y$ into a second-countable metric Borel space $Y$, and a measurable map
$y : \Omega \to Y$, the implicit solution fiber
$\omega \mapsto \{u \in F(\omega) \mid g(\omega, u) = y(\omega)\}$ is weakly measurable. -/
theorem isWeaklyMeasurableMultifunction_compact_fiber {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (hF_ne : ∀ ω, (F ω).Nonempty) (hF_compact : ∀ ω, IsCompact (F ω))
    (hF_meas : IsWeaklyMeasurableMultifunction F)
    {g : Ω → U → Y} (hg : IsCaratheodoryMap g) {y : Ω → Y} (hy : Measurable y) :
    IsWeaklyMeasurableMultifunction (fun ω ↦ {u ∈ F ω | g ω u = y ω}) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable U
  -- Step 1: Extract a Castaing sequence for `F` and establish closed-hitting measurability.
  have hF_closed : ∀ ω, IsClosed (F ω) := fun ω ↦ (hF_compact ω).isClosed
  obtain ⟨s, hs⟩ :=
    (castaingRepresentation_iff_exists_isCastaingSequence hF_ne hF_closed).mp hF_meas
  have h_closed_hit : ∀ K : Set U, IsClosed K → K.Nonempty →
      MeasurableSet {ω | ({u ∈ F ω | g ω u = y ω} ∩ K).Nonempty} := by
    intro K hK_closed hK_ne
    have h_eq : {ω | ({u ∈ F ω | g ω u = y ω} ∩ K).Nonempty} =
        ⋂ n : ℕ, ⋃ k : ℕ,
          ((fun ω ↦ Metric.infDist (s k ω) K) ⁻¹' Set.Iio (((n : ℝ) + 1)⁻¹)) ∩
          ((fun ω ↦ dist (g ω (s k ω)) (y ω)) ⁻¹' Set.Iio (((n : ℝ) + 1)⁻¹)) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, mem_Iio]
      exact compact_fiber_inter_closed_iff hF_compact hg hs hK_closed hK_ne ω
    rw [h_eq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
    have h_inf_meas : Measurable (fun ω ↦ Metric.infDist (s k ω) K) :=
      (Metric.continuous_infDist_pt (s := K)).measurable.comp (hs.measurable k)
    have h_g_meas : Measurable (fun ω ↦ g ω (s k ω)) :=
      measurable_caratheodory_comp hg (hs.measurable k)
    have h_dist_meas : Measurable (fun ω ↦ dist (g ω (s k ω)) (y ω)) :=
      h_g_meas.dist hy
    exact (h_inf_meas measurableSet_Iio).inter (h_dist_meas measurableSet_Iio)
  -- Step 2: Decompose any open `V` into countably many nonempty closed balls.
  intro V hV
  rcases isEmpty_or_nonempty U with _ | _
  · have h_eq : {ω | ({u ∈ F ω | g ω u = y ω} ∩ V).Nonempty} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨u, _⟩ ↦ isEmptyElim u
    rw [h_eq]
    exact MeasurableSet.empty
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq U
    let I := {q : ℕ × ℕ // Metric.closedBall (d q.1) (((q.2 : ℝ) + 1)⁻¹) ⊆ V}
    have hV_eq : V = ⋃ p : I, Metric.closedBall (d p.1.1) (((p.1.2 : ℝ) + 1)⁻¹) :=
      open_eq_iUnion_dense_closedBalls d hd hV
    have h_eq : {ω | ({u ∈ F ω | g ω u = y ω} ∩ V).Nonempty} =
        ⋃ p : I, {ω | ({u ∈ F ω | g ω u = y ω} ∩
          Metric.closedBall (d p.1.1) (((p.1.2 : ℝ) + 1)⁻¹)).Nonempty} := by
      ext ω
      conv_lhs => rw [hV_eq]
      simp [Set.inter_iUnion, Set.nonempty_iUnion]
    rw [h_eq]
    refine MeasurableSet.iUnion fun p ↦ h_closed_hit _ Metric.isClosed_closedBall ?_
    exact ⟨d p.1.1, Metric.mem_closedBall_self (by positivity)⟩

/-- **Filippov's implicit measurable inverse lemma**: let $F : \Omega \to \mathcal{P}(U)$ be a
weakly measurable multifunction with nonempty compact values in a Polish Borel space $U$, let
$g : \Omega \to U \to Y$ be a Carathéodory map into a second-countable metric Borel space $Y$,
and let $y : \Omega \to Y$ be measurable such that $\exists u \in F(\omega), g(\omega, u) =
y(\omega)$ for every $\omega \in \Omega$. Then there exists a measurable selector
$u : \Omega \to U$ with $u(\omega) \in F(\omega)$ and $g(\omega, u(\omega)) = y(\omega)$ for all
$\omega \in \Omega$. -/
theorem filippov_implicitMeasurable_selector {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (hF_ne : ∀ ω, (F ω).Nonempty) (hF_compact : ∀ ω, IsCompact (F ω))
    (hF_meas : IsWeaklyMeasurableMultifunction F)
    {g : Ω → U → Y} (hg : IsCaratheodoryMap g) {y : Ω → Y} (hy : Measurable y)
    (hy_mem : ∀ ω, ∃ u ∈ F ω, g ω u = y ω) :
    ∃ u : Ω → U, Measurable u ∧ ∀ ω, u ω ∈ F ω ∧ g ω (u ω) = y ω := by
  let G : Ω → Set U := fun ω ↦ {u ∈ F ω | g ω u = y ω}
  have hG_ne : ∀ ω, (G ω).Nonempty := fun ω ↦ hy_mem ω
  have hG_closed : ∀ ω, IsClosed (G ω) := fun ω ↦
    (hF_compact ω).isClosed.inter (isClosed_singleton.preimage (hg.continuous ω))
  have hG_meas : IsWeaklyMeasurableMultifunction G :=
    isWeaklyMeasurableMultifunction_compact_fiber hF_ne hF_compact hF_meas hg hy
  exact TauCeti.exists_measurable_forall_mem hG_closed hG_ne hG_meas

end CaratheodoryAndFilippov

section NonVacuityAndSharpness

private noncomputable def unitRatEnum (n : ℕ) : ℝ :=
  min 1 (((Nat.unpair n).1 : ℝ) / (((Nat.unpair n).2 : ℝ) + 1))

private lemma unitRatEnum_nonneg (n : ℕ) : 0 ≤ unitRatEnum n := by
  unfold unitRatEnum
  exact le_min zero_le_one (by positivity)

private lemma unitRatEnum_le_one (n : ℕ) : unitRatEnum n ≤ 1 :=
  min_le_left _ _

private lemma unitRatEnum_pair_of_le {p q : ℕ} (hpq : p ≤ q + 1) :
    unitRatEnum (Nat.pair p q) = (p : ℝ) / ((q : ℝ) + 1) := by
  unfold unitRatEnum
  rw [Nat.unpair_pair]
  have h_le : (p : ℝ) / ((q : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hpq
  exact min_eq_right h_le

private lemma mem_Icc_abs_of_unitRatEnum (n : ℕ) (ω : ℝ) :
    (-|ω| - 1) + unitRatEnum n * (2 * (|ω| + 1)) ∈ Set.Icc (-|ω| - 1) (|ω| + 1) := by
  have h0 : 0 ≤ unitRatEnum n := unitRatEnum_nonneg n
  have h1 : unitRatEnum n ≤ 1 := unitRatEnum_le_one n
  have hL : 0 ≤ 2 * (|ω| + 1) := by linarith [abs_nonneg ω]
  have hmul_lo : 0 ≤ unitRatEnum n * (2 * (|ω| + 1)) := mul_nonneg h0 hL
  have hmul_hi : unitRatEnum n * (2 * (|ω| + 1)) ≤ 1 * (2 * (|ω| + 1)) :=
    mul_le_mul_of_nonneg_right h1 hL
  exact ⟨by linarith, by linarith⟩

private lemma not_measurableSet_comap_sq_Iio_zero :
    ¬ @MeasurableSet ℝ (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance)
      (Set.Iio (0 : ℝ)) := by
  rintro ⟨t, _, ht⟩
  have h_neg : (-1 : ℝ) ∈ (fun x : ℝ ↦ x ^ 2) ⁻¹' t := by
    rw [ht]
    exact neg_one_lt_zero
  have h_pos : (1 : ℝ) ∈ (fun x : ℝ ↦ x ^ 2) ⁻¹' t := by
    simpa using h_neg
  rw [ht] at h_pos
  exact not_lt.mpr zero_le_one h_pos

private theorem exists_castaingSequence_Icc_abs :
    ∃ s : ℕ → ℝ → ℝ,
      IsCastaingSequence (fun ω : ℝ ↦ Set.Icc (-|ω| - 1) (|ω| + 1)) s := by
  let s : ℕ → ℝ → ℝ := fun n ω ↦ (-|ω| - 1) + unitRatEnum n * (2 * (|ω| + 1))
  refine ⟨s, ?_, fun n ω ↦ mem_Icc_abs_of_unitRatEnum n ω, ?_⟩
  · -- Step 1: Each affine-rational selector `s n` is continuous and hence Borel measurable.
    intro n
    have h_cont : Continuous (s n) := by
      dsimp only [s]
      fun_prop
    exact h_cont.measurable
  · -- Step 2: Prove pointwise density of `s n ω` in `[-|ω| - 1, |ω| + 1]`.
    intro ω
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      let L : ℝ := 2 * (|ω| + 1)
      have hL_pos : 0 < L := by dsimp only [L]; linarith [abs_nonneg ω]
      let θ : ℝ := (x - (-|ω| - 1)) / L
      have hθ_nonneg : 0 ≤ θ := div_nonneg (by linarith [hx.1]) hL_pos.le
      have hθ_le_one : θ ≤ 1 := by
        rw [div_le_one hL_pos]
        dsimp only [L]
        linarith [hx.2]
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt (div_pos hε hL_pos)
      let p : ℕ := Nat.floor (θ * ((q : ℝ) + 1))
      have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hp_le_nat : p ≤ q + 1 := by
        refine Nat.floor_le_of_le ?_
        have h_prod : θ * ((q : ℝ) + 1) ≤ 1 * ((q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hθ_le_one hq_pos.le
        simpa [Nat.cast_add, Nat.cast_one] using h_prod
      have hp_le : (p : ℝ) ≤ θ * ((q : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg hθ_nonneg hq_pos.le)
      have hp_lt : θ * ((q : ℝ) + 1) < (p : ℝ) + 1 :=
        Nat.lt_floor_add_one (θ * ((q : ℝ) + 1))
      refine ⟨Nat.pair p q, ?_⟩
      have hs_eq : s (Nat.pair p q) ω =
          (-|ω| - 1) + ((p : ℝ) / ((q : ℝ) + 1)) * L := by
        dsimp only [s, L]
        rw [unitRatEnum_pair_of_le hp_le_nat]
      have hx_eq : x = (-|ω| - 1) + θ * L := by
        dsimp only [θ]
        field_simp [hL_pos.ne']
        ring
      rw [Real.dist_eq, hs_eq, hx_eq]
      have h_sub : (-|ω| - 1 + θ * L) - (-|ω| - 1 + (p : ℝ) / ((q : ℝ) + 1) * L) =
          (θ - (p : ℝ) / ((q : ℝ) + 1)) * L := by ring
      rw [h_sub, abs_mul, abs_of_pos hL_pos]
      have h_diff_nonneg : 0 ≤ θ - (p : ℝ) / ((q : ℝ) + 1) := by
        rw [sub_nonneg, div_le_iff₀ hq_pos]
        exact hp_le
      have h_diff_lt : θ - (p : ℝ) / ((q : ℝ) + 1) < 1 / ((q : ℝ) + 1) := by
        have h1 : θ * ((q : ℝ) + 1) - (p : ℝ) < 1 := by linarith
        calc
          θ - (p : ℝ) / ((q : ℝ) + 1) = (θ * ((q : ℝ) + 1) - (p : ℝ)) / ((q : ℝ) + 1) := by
            field_simp [hq_pos.ne']
          _ < 1 / ((q : ℝ) + 1) := div_lt_div_of_pos_right h1 hq_pos
      rw [abs_of_nonneg h_diff_nonneg]
      calc
        (θ - (p : ℝ) / ((q : ℝ) + 1)) * L < (1 / ((q : ℝ) + 1)) * L :=
          mul_lt_mul_of_pos_right h_diff_lt hL_pos
        _ < (ε / L) * L := mul_lt_mul_of_pos_right hq hL_pos
        _ = ε := div_mul_cancel₀ ε hL_pos.ne'
    · refine isClosed_Icc.closure_subset_iff.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact mem_Icc_abs_of_unitRatEnum n ω

private theorem isWeaklyMeasurableMultifunction_Icc_abs :
    IsWeaklyMeasurableMultifunction (fun ω : ℝ ↦ Set.Icc (-|ω| - 1) (|ω| + 1)) := by
  obtain ⟨_, hs⟩ := exists_castaingSequence_Icc_abs
  exact hs.isWeaklyMeasurable

private theorem isCaratheodoryMap_sq_add :
    IsCaratheodoryMap (fun (ω u : ℝ) ↦ u ^ 2 + ω) :=
  ⟨fun _ ↦ (continuous_const.add continuous_id).measurable,
    fun _ ↦ (continuous_pow 2).add continuous_const⟩

-- Concrete non-vacuity check: Filippov's implicit measurable inverse applies to
-- `F(ω) = [-|ω| - 1, |ω| + 1]`, `g(ω, u) = u ^ 2 + ω`, and `y(ω) = ω + (|ω| / 2) ^ 2`.
example :
    ∃ u : ℝ → ℝ, Measurable u ∧
      ∀ ω, u ω ∈ Set.Icc (-|ω| - 1) (|ω| + 1) ∧ u ω ^ 2 + ω = ω + (|ω| / 2) ^ 2 :=
  filippov_implicitMeasurable_selector
    (F := fun ω : ℝ ↦ Set.Icc (-|ω| - 1) (|ω| + 1))
    (fun ω ↦ ⟨0, by linarith [abs_nonneg ω], by linarith [abs_nonneg ω]⟩)
    (fun _ ↦ isCompact_Icc)
    isWeaklyMeasurableMultifunction_Icc_abs
    isCaratheodoryMap_sq_add
    (continuous_id.add ((continuous_abs.div_const 2).pow 2)).measurable
    (fun ω ↦ ⟨|ω| / 2, ⟨by linarith [abs_nonneg ω], by linarith [abs_nonneg ω]⟩, by ring⟩)

-- Negative sharpness check: under the pullback σ-algebra of `x ↦ x ^ 2`, `{x}` is nonempty and
-- compact-valued, yet neither weakly measurable nor admits a measurable selector.
example :
    (∀ x : ℝ, ({x} : Set ℝ).Nonempty) ∧
    (∀ x : ℝ, IsCompact ({x} : Set ℝ)) ∧
    ¬ @IsWeaklyMeasurableMultifunction ℝ ℝ
      (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) inferInstance (fun x ↦ {x}) ∧
    ¬ ∃ s : ℝ → ℝ,
      @Measurable ℝ ℝ (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) inferInstance s ∧
      ∀ x, s x ∈ ({x} : Set ℝ) := by
  refine ⟨fun x ↦ Set.singleton_nonempty x, fun _ ↦ isCompact_singleton, fun h ↦ ?_, ?_⟩
  · have h_meas := h (Set.Iio (0 : ℝ)) isOpen_Iio
    have h_eq : {x : ℝ | ({x} ∩ Set.Iio (0 : ℝ)).Nonempty} = Set.Iio (0 : ℝ) := by
      ext x
      simp
    rw [h_eq] at h_meas
    exact not_measurableSet_comap_sq_Iio_zero h_meas
  · rintro ⟨s, hs_meas, hs_mem⟩
    have hs_id : s = id := funext fun x ↦ Set.mem_singleton_iff.mp (hs_mem x)
    rw [hs_id] at hs_meas
    exact not_measurableSet_comap_sq_Iio_zero (hs_meas measurableSet_Iio)

end NonVacuityAndSharpness

end PaperLib.MeasureTheory.Selection
