/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Effros Measurability, Castaing Representations, Measurable Maximum, and Filippov Selection

This module develops the measurable-selection toolkit for correspondences (set-valued maps) into
Polish and separable metric spaces under standard Lean axioms, covering Castaing representations,
distance-function characterizations of Effros weak measurability, Carathéodory joint measurability
and image preservation, Jankov–von Neumann measurable projection and uniformization, the
Aliprantis–Border measurable maximum theorem, and Filippov's implicit measurable-control selection
lemma.

## Main results

- `PaperLib.MeasureTheory.Selection.castaingRepresentation_iff_closedEffrosMeas`: Castaing
  representation characterizing Effros weak measurability of nonempty closed-valued correspondences
  into Polish Borel spaces.
- `PaperLib.MeasureTheory.Selection.measurable_infDist_of_isEffrosMeasurable`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_of_forall_measurable_infDist`,
  `PaperLib.MeasureTheory.Selection.effrosMeasurable_iff_forall_measurable_infDist`,
  `PaperLib.MeasureTheory.Selection.effrosMeasurable_tfae_infDist_castaing`: distance-function
  characterization and three-way `List.TFAE` equivalence for Effros weak measurability on separable
  and complete separable metric spaces.
- `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_closure`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_iUnion`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_inter_isOpen`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_comp_measurable`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_Icc`: stability of Effros measurability
  under topological closure, countable unions, open intersections, measurable pullbacks, and moving
  compact intervals.
- `PaperLib.MeasureTheory.Selection.measurable_caratheodory_uncurry`,
  `PaperLib.MeasureTheory.Selection.measurable_comp_of_caratheodory`,
  `PaperLib.MeasureTheory.Selection.measurable_infDist_comp_of_isEffrosMeasurable`,
  `PaperLib.MeasureTheory.Selection.measurableSet_mem_of_isEffrosMeasurable`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_image_caratheodory`,
  `PaperLib.MeasureTheory.Selection.measurableSet_mem_image_caratheodory`: Carathéodory joint
  measurability, pointwise membership loci, and image correspondences.
- `PaperLib.MeasureTheory.Selection.measurableProjection_analytic_nullMeasurable`,
  `PaperLib.MeasureTheory.Selection.measurableProjection_analytic_of_complete`,
  `PaperLib.MeasureTheory.Selection.jankovVonNeumann_measurableSelection_ae_on_proj`,
  `PaperLib.MeasureTheory.Selection.jankovVonNeumann_measurableSelection_ae`,
  `PaperLib.MeasureTheory.Selection.jankovVonNeumann_measurableSelection_on_proj_of_complete`,
  `PaperLib.MeasureTheory.Selection.jankovVonNeumann_measurableSelection_of_complete`: Jankov–von
  Neumann measurable projection and uniformization theorems over general and complete `SFinite`
  measure spaces.
- `PaperLib.MeasureTheory.Selection.measurable_sInf_caratheodoryIntegrand`,
  `PaperLib.MeasureTheory.Selection.measurable_sSup_caratheodoryIntegrand`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_argmin_caratheodoryIntegrand`,
  `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_argmax_caratheodoryIntegrand`,
  `PaperLib.MeasureTheory.Selection.measurableArgmin_caratheodoryIntegrand_exists`,
  `PaperLib.MeasureTheory.Selection.measurableArgmax_caratheodoryIntegrand_exists`:
  Aliprantis–Border measurable maximum, argmin/argmax correspondences, and everywhere measurable
  optimal selectors.
- `PaperLib.MeasureTheory.Selection.isEffrosMeasurable_filippovFiber`,
  `PaperLib.MeasureTheory.Selection.filippovImplicitLemma_compactControl_select`,
  `PaperLib.MeasureTheory.Selection.filippovImplicitLemma_ae_compactControl_select`: Filippov's
  implicit measurable-control selection lemma everywhere and `μ`-almost everywhere without
  completeness of `μ`.

## References

* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*, 3rd ed.,
  Springer-Verlag, Berlin, 2006, Ch. 18 (Sections 18.1–18.3, Theorem 18.19).
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. II, Ch. 6 (Sections 6.9–6.10), doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics 580, Springer-Verlag, Berlin–New York, 1977, Chapter III (Theorems III.9, III.14,
  III.30).
* A. F. Filippov, *On certain questions in the theory of optimal control*, SIAM J. Control **1**
  (1962), 76–84.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Theorems 18.1 and 29.7,
  doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.

## Tags

measurable selection, Effros measurability, Castaing representation, Jankov-von Neumann,
Aliprantis-Border, Filippov lemma, Caratheodory map
-/

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped MeasureTheory

public section

namespace PaperLib.MeasureTheory.Selection

/-! ### Section 1: Effros Measurability, Distance Functions, and Castaing Representation -/

/-- **Castaing representation theorem**: for a nonempty closed-valued correspondence `F : Ω → Set X`
into a Polish Borel space `X`, Effros weak measurability is equivalent to the existence of a
countable family of measurable selectors `f : ℕ → Ω → X` whose range is pointwise dense in `F`. -/
theorem castaingRepresentation_iff_closedEffrosMeas
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω)) :
    IsEffrosMeasurable F ↔
      ∃ f : ℕ → Ω → X, (∀ n, Measurable (f n)) ∧ (∀ n ω, f n ω ∈ F ω) ∧
        ∀ ω, F ω = closure (Set.range (fun n ↦ f n ω)) :=
  isEffrosMeasurable_iff_exists_castaing_seq h_ne h_closed

private lemma preimage_ball_eq_preimage_infDist
    {Ω X : Type*} [MetricSpace X] {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (x : X) (r : ℝ) :
    SetValuedMap.preimage F (Metric.ball x r) =
      (fun ω ↦ Metric.infDist x (F ω)) ⁻¹' Set.Iio r := by
  ext ω
  simp only [SetValuedMap.mem_preimage_iff, Set.mem_preimage, Set.mem_Iio,
    Metric.infDist_lt_iff (h_ne ω)]
  constructor
  · rintro ⟨y, hyF, hyB⟩
    exact ⟨y, hyF, dist_comm x y ▸ Metric.mem_ball.mp hyB⟩
  · rintro ⟨y, hyF, hlt⟩
    exact ⟨y, hyF, Metric.mem_ball.mpr (dist_comm y x ▸ hlt)⟩

/-- A nonempty-valued Effros-measurable correspondence into a metric space has measurable distance
functions `ω ↦ Metric.infDist x (F ω)` for every point `x : X`. -/
theorem measurable_infDist_of_isEffrosMeasurable
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (hF : IsEffrosMeasurable F) (x : X) :
    Measurable (fun ω ↦ Metric.infDist x (F ω)) := by
  refine measurable_of_Iio fun r ↦ ?_
  by_cases hr : 0 < r
  · rw [← preimage_ball_eq_preimage_infDist h_ne x r]
    exact hF (Metric.ball x r) Metric.isOpen_ball
  · have hEq : (fun ω ↦ Metric.infDist x (F ω)) ⁻¹' Set.Iio r = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (not_lt.mp hr) Metric.infDist_nonneg
    rw [hEq]
    exact MeasurableSet.empty

/-- Conversely, in a separable metric space, measurability of `ω ↦ Metric.infDist x (F ω)` for all
`x : X` implies Effros weak measurability of a nonempty-valued correspondence `F : Ω → Set X`. -/
theorem isEffrosMeasurable_of_forall_measurable_infDist
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (hdist : ∀ x : X, Measurable (fun ω ↦ Metric.infDist x (F ω))) :
    IsEffrosMeasurable F := by
  intro U hU
  rcases isEmpty_or_nonempty X with hX | hX
  · have hEq : SetValuedMap.preimage F U = ∅ := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _⟩
      exact hX.false y
    rw [hEq]
    exact MeasurableSet.empty
  · let d : ℕ → X := TopologicalSpace.denseSeq X
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
    have hU_eq : U = ⋃ (n : ℕ) (m : ℕ)
        (_ : Metric.ball (d n) (1 / ((m : ℝ) + 1)) ⊆ U),
        Metric.ball (d n) (1 / ((m : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hy
        rcases Metric.isOpen_iff.mp hU y hy with ⟨ε, hε, hball⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        rcases Metric.mem_closure_iff.mp (hd y) (1 / ((m : ℝ) + 1)) hpos with ⟨z, ⟨n, rfl⟩, hdy⟩
        refine ⟨n, m, ?_, Metric.mem_ball.mpr (dist_comm (d n) y ▸ hdy)⟩
        intro w hw
        apply hball
        rw [Metric.mem_ball] at hw ⊢
        calc dist w y ≤ dist w (d n) + dist (d n) y := dist_triangle w (d n) y
          _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
              rw [dist_comm (d n) y]
              linarith
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring
      · rintro ⟨n, m, hsub, hy⟩
        exact hsub hy
    have hpre : SetValuedMap.preimage F U = ⋃ (n : ℕ) (m : ℕ)
        (_ : Metric.ball (d n) (1 / ((m : ℝ) + 1)) ⊆ U),
        SetValuedMap.preimage F (Metric.ball (d n) (1 / ((m : ℝ) + 1))) := by
      conv_lhs => rw [hU_eq]
      simp only [SetValuedMap.preimage_iUnion]
    rw [hpre]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ ?_
    rw [preimage_ball_eq_preimage_infDist h_ne (d n)]
    exact (hdist (d n)) measurableSet_Iio

/-- **Distance-function characterization of Effros measurability**: for a nonempty-valued
correspondence `F : Ω → Set X` into a separable metric space, Effros weak measurability is
equivalent to measurability of `ω ↦ Metric.infDist x (F ω)` for every `x : X`. -/
theorem effrosMeasurable_iff_forall_measurable_infDist
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) :
    IsEffrosMeasurable F ↔
      ∀ x : X, Measurable (fun ω ↦ Metric.infDist x (F ω)) :=
  ⟨measurable_infDist_of_isEffrosMeasurable h_ne,
    isEffrosMeasurable_of_forall_measurable_infDist h_ne⟩

/-- **Three-way equivalence for Effros measurability**: for a nonempty closed-valued correspondence
into a complete separable metric Borel space, Effros weak measurability, distance-function
measurability, and existence of a Castaing representation are equivalent. -/
theorem effrosMeasurable_tfae_infDist_castaing
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty) (h_closed : ∀ ω, IsClosed (F ω)) :
    List.TFAE [
      IsEffrosMeasurable F,
      ∀ x : X, Measurable (fun ω ↦ Metric.infDist x (F ω)),
      ∃ f : ℕ → Ω → X, (∀ n, Measurable (f n)) ∧ (∀ n ω, f n ω ∈ F ω) ∧
        ∀ ω, F ω = closure (Set.range (fun n ↦ f n ω))
    ] := by
  tfae_have 1 ↔ 2 := effrosMeasurable_iff_forall_measurable_infDist h_ne
  tfae_have 1 ↔ 3 := castaingRepresentation_iff_closedEffrosMeas h_ne h_closed
  tfae_finish

/-- Pointwise topological closure preserves Effros weak measurability. -/
theorem isEffrosMeasurable_closure
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsEffrosMeasurable F) :
    IsEffrosMeasurable (fun ω ↦ closure (F ω)) := by
  intro U hU
  have hEq : SetValuedMap.preimage (fun ω ↦ closure (F ω)) U = SetValuedMap.preimage F U := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff]
    exact closure_inter_open_nonempty_iff hU
  rw [hEq]
  exact hF U hU

/-- Countable unions preserve Effros weak measurability. -/
theorem isEffrosMeasurable_iUnion
    {Ω X : Type*} {ι : Sort*} [Countable ι] [MeasurableSpace Ω] [TopologicalSpace X]
    {F : ι → Ω → Set X} (hF : ∀ i, IsEffrosMeasurable (F i)) :
    IsEffrosMeasurable (fun ω ↦ ⋃ i, F i ω) := by
  intro U hU
  have hEq : SetValuedMap.preimage (fun ω ↦ ⋃ i, F i ω) U =
      ⋃ i, SetValuedMap.preimage (F i) U := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.Nonempty,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨i, hx⟩, hxU⟩
      exact ⟨i, x, hx, hxU⟩
    · rintro ⟨i, x, hx, hxU⟩
      exact ⟨x, ⟨i, hx⟩, hxU⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun i ↦ hF i U hU

/-- Intersecting an Effros-measurable correspondence with a fixed open set preserves Effros
measurability. -/
theorem isEffrosMeasurable_inter_isOpen
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsEffrosMeasurable F)
    {W : Set X} (hW : IsOpen W) :
    IsEffrosMeasurable (fun ω ↦ F ω ∩ W) := by
  intro U hU
  have hEq : SetValuedMap.preimage (fun ω ↦ F ω ∩ W) U = SetValuedMap.preimage F (W ∩ U) := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.inter_assoc]
  rw [hEq]
  exact hF (W ∩ U) (hW.inter hU)

/-- Pulling back an Effros-measurable correspondence along a measurable map preserves Effros
measurability. -/
theorem isEffrosMeasurable_comp_measurable
    {Ω' Ω X : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω] [TopologicalSpace X]
    {F : Ω → Set X} (hF : IsEffrosMeasurable F)
    {φ : Ω' → Ω} (hφ : Measurable φ) :
    IsEffrosMeasurable (fun ω' ↦ F (φ ω')) := by
  intro U hU
  have hEq : SetValuedMap.preimage (fun ω' ↦ F (φ ω')) U = φ ⁻¹' SetValuedMap.preimage F U := by
    ext ω'
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_preimage]
  rw [hEq]
  exact hφ (hF U hU)

private noncomputable def unitRatSeq (n : ℕ) : ℝ :=
  ((Nat.unpair n).1 : ℝ) / (((Nat.unpair n).1 : ℝ) + ((Nat.unpair n).2 : ℝ) + 1)

private lemma unitRatSeq_nonneg (n : ℕ) : 0 ≤ unitRatSeq n := by
  unfold unitRatSeq
  positivity

private lemma unitRatSeq_le_one (n : ℕ) : unitRatSeq n ≤ 1 := by
  unfold unitRatSeq
  rw [div_le_one (by positivity)]
  have h2 : (0 : ℝ) ≤ ((Nat.unpair n).2 : ℝ) := Nat.cast_nonneg _
  linarith

private lemma exists_unitRatSeq_abs_sub_lt {s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 < η) :
    ∃ n : ℕ, |unitRatSeq n - s| < η := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hη)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let p : ℕ := min m ⌊s * ((m : ℝ) + 1)⌋₊
  have hp_le : p ≤ m := min_le_left m _
  let q : ℕ := m - p
  refine ⟨Nat.pair p q, ?_⟩
  have hval : unitRatSeq (Nat.pair p q) = (p : ℝ) / ((m : ℝ) + 1) := by
    unfold unitRatSeq
    rw [Nat.unpair_pair]
    have hpq : (p : ℝ) + (q : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hp_le
    rw [hpq]
  rw [hval]
  by_cases hfl : ⌊s * ((m : ℝ) + 1)⌋₊ ≤ m
  · have hp_eq : p = ⌊s * ((m : ℝ) + 1)⌋₊ := min_eq_right hfl
    have h1 : (p : ℝ) ≤ s * ((m : ℝ) + 1) := by
      rw [hp_eq]
      exact Nat.floor_le (by positivity)
    have h2 : s * ((m : ℝ) + 1) < (p : ℝ) + 1 := by
      rw [hp_eq]
      exact Nat.lt_floor_add_one _
    have hlo : (p : ℝ) / ((m : ℝ) + 1) ≤ s := (div_le_iff₀ hm_pos).mpr h1
    have hhi : s - (p : ℝ) / ((m : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm_pos]
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
    linarith
  · have hge : m + 1 ≤ ⌊s * ((m : ℝ) + 1)⌋₊ := Nat.succ_le_of_lt (not_le.mp hfl)
    have hge' : (m : ℝ) + 1 ≤ s * ((m : ℝ) + 1) := by
      calc (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊s * ((m : ℝ) + 1)⌋₊ : ℝ) := by exact_mod_cast hge
        _ ≤ s * ((m : ℝ) + 1) := Nat.floor_le (by positivity)
    have hs_eq : s = 1 := by
      have : 1 ≤ s := by nlinarith
      linarith
    have hp_eq : p = m := min_eq_left (le_of_lt (not_le.mp hfl))
    rw [hs_eq, hp_eq]
    have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
      field_simp
      ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
    linarith

/-- Any compact-interval correspondence `ω ↦ Set.Icc (a ω) (b ω)` with measurable endpoints
`a ω ≤ b ω` is Effros weakly measurable. -/
theorem isEffrosMeasurable_Icc
    {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hle : ∀ ω, a ω ≤ b ω) :
    IsEffrosMeasurable (fun ω ↦ Set.Icc (a ω) (b ω)) := by
  have h_ne : ∀ ω, (Set.Icc (a ω) (b ω)).Nonempty := fun ω ↦ Set.nonempty_Icc.mpr (hle ω)
  have h_closed : ∀ ω, IsClosed (Set.Icc (a ω) (b ω)) := fun _ ↦ isClosed_Icc
  rw [castaingRepresentation_iff_closedEffrosMeas h_ne h_closed]
  refine ⟨fun n ω ↦ (1 - unitRatSeq n) * a ω + unitRatSeq n * b ω, ?_, ?_, ?_⟩
  · intro n
    exact (measurable_const.mul ha).add (measurable_const.mul hb)
  · intro n ω
    have ht0 : 0 ≤ unitRatSeq n := unitRatSeq_nonneg n
    have ht1 : unitRatSeq n ≤ 1 := unitRatSeq_le_one n
    constructor <;> nlinarith [hle ω]
  · intro ω
    apply subset_antisymm
    · intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hab : a ω = b ω
      · refine ⟨(1 - unitRatSeq 0) * a ω + unitRatSeq 0 * b ω, ⟨0, rfl⟩, ?_⟩
        have hx_eq : x = a ω := le_antisymm (hab ▸ hx.2) hx.1
        have hf_eq : (1 - unitRatSeq 0) * a ω + unitRatSeq 0 * b ω = a ω := by
          rw [hab]; ring
        rw [hx_eq, hf_eq, dist_self]
        exact hε
      · have hlt : a ω < b ω := lt_of_le_of_ne (hle ω) hab
        have hdiff : 0 < b ω - a ω := sub_pos.mpr hlt
        let s : ℝ := (x - a ω) / (b ω - a ω)
        have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) hdiff.le
        have hs1 : s ≤ 1 := (div_le_one hdiff).mpr (by linarith [hx.2])
        obtain ⟨n, hn⟩ := exists_unitRatSeq_abs_sub_lt hs0 hs1 (div_pos hε hdiff)
        refine ⟨(1 - unitRatSeq n) * a ω + unitRatSeq n * b ω, ⟨n, rfl⟩, ?_⟩
        rw [Real.dist_eq]
        have hlin : x - ((1 - unitRatSeq n) * a ω + unitRatSeq n * b ω) =
            -(unitRatSeq n - s) * (b ω - a ω) := by
          dsimp [s]
          field_simp [hdiff.ne']
          ring
        rw [hlin, abs_mul, abs_neg, abs_of_pos hdiff]
        exact (lt_div_iff₀ hdiff).mp hn
    · refine closure_minimal ?_ isClosed_Icc
      rintro _ ⟨n, rfl⟩
      have ht0 : 0 ≤ unitRatSeq n := unitRatSeq_nonneg n
      have ht1 : unitRatSeq n ≤ 1 := unitRatSeq_le_one n
      constructor <;> nlinarith [hle ω]

/-- **Joint measurability of Carathéodory maps**: if `U` is separable pseudometrizable Borel and
`Y` is pseudometrizable Borel, then any Carathéodory map `h : Ω → U → Y` (measurable in `ω` for
each fixed `u`, continuous in `u` for each fixed `ω`) is jointly measurable on `Ω × U`. -/
theorem measurable_caratheodory_uncurry
    {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [SeparableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω)) :
    Measurable (Function.uncurry h) := by
  classical
  rcases isEmpty_or_nonempty U with hU | hU
  · intro s _
    have hEq : Function.uncurry h ⁻¹' s = ∅ := by
      ext p
      exact (hU.false p.2).elim
    rw [hEq]
    exact MeasurableSet.empty
  · let _ : PseudoMetricSpace U := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U
    let q : ℕ → U := TopologicalSpace.denseSeq U
    have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq U
    have hex : ∀ (k : ℕ) (u : U), ∃ n : ℕ, dist u (q n) < 1 / ((k : ℝ) + 1) := by
      intro k u
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rcases Metric.mem_closure_iff.mp (hq u) (1 / ((k : ℝ) + 1)) hpos with ⟨z, ⟨n, rfl⟩, hdu⟩
      exact ⟨n, hdu⟩
    let idx : ℕ → U → ℕ := fun k u ↦ Nat.find (hex k u)
    have hidx_meas : ∀ (k n : ℕ), MeasurableSet (idx k ⁻¹' {n}) := by
      intro k n
      have hEq : idx k ⁻¹' {n} =
          {u : U | dist u (q n) < 1 / ((k : ℝ) + 1)} \
            ⋃ j < n, {u : U | dist u (q j) < 1 / ((k : ℝ) + 1)} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
          Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact Nat.find_eq_iff (hex k u)
      rw [hEq]
      refine MeasurableSet.diff ?_ ?_
      · exact (continuous_id.dist continuous_const).measurable measurableSet_Iio
      · exact MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦
          (continuous_id.dist continuous_const).measurable measurableSet_Iio
    let approx : ℕ → Ω × U → Y := fun k p ↦ h p.1 (q (idx k p.2))
    have happrox_meas : ∀ k : ℕ, Measurable (approx k) := by
      intro k s hs
      have hEq : approx k ⁻¹' s =
          ⋃ n : ℕ, ((fun ω ↦ h ω (q n)) ⁻¹' s) ×ˢ (idx k ⁻¹' {n}) := by
        ext ⟨ω, u⟩
        simp only [approx, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
          Set.mem_singleton_iff]
        constructor
        · intro hmem
          exact ⟨idx k u, hmem, rfl⟩
        · rintro ⟨n, hmem, hn⟩
          rwa [hn]
      rw [hEq]
      exact MeasurableSet.iUnion fun n ↦ (h_meas (q n) hs).prod (hidx_meas k n)
    have htendsto : Tendsto approx atTop (𝓝 (Function.uncurry h)) := by
      rw [tendsto_pi_nhds]
      intro ⟨ω, u⟩
      have hq_lim : Tendsto (fun k ↦ q (idx k u)) atTop (𝓝 u) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        rw [dist_comm]
        have hlt : dist u (q (idx k u)) < 1 / ((k : ℝ) + 1) := Nat.find_spec (hex k u)
        have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
          gcongr
        linarith
      exact ((h_cont ω).tendsto u).comp hq_lim
    exact measurable_of_tendsto_metrizable happrox_meas htendsto

/-- Composition of a Carathéodory map `h : Ω → U → Y` with a measurable map `u : Ω → U` is
measurable. -/
theorem measurable_comp_of_caratheodory
    {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [SeparableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω))
    {u : Ω → U} (hu : Measurable u) :
    Measurable (fun ω ↦ h ω (u ω)) :=
  (measurable_caratheodory_uncurry h_meas h_cont).comp (measurable_id.prodMk hu)

/-- For a nonempty-valued Effros-measurable correspondence `F : Ω → Set X` into a separable metric
Borel space and a measurable map `y : Ω → X`, the distance `ω ↦ Metric.infDist (y ω) (F ω)` is
measurable. -/
theorem measurable_infDist_comp_of_isEffrosMeasurable
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_ne : ∀ ω, (F ω).Nonempty)
    (hF : IsEffrosMeasurable F)
    {y : Ω → X} (hy : Measurable y) :
    Measurable (fun ω ↦ Metric.infDist (y ω) (F ω)) :=
  measurable_comp_of_caratheodory
    (h := fun ω x ↦ Metric.infDist x (F ω))
    (fun x ↦ measurable_infDist_of_isEffrosMeasurable h_ne hF x)
    (fun ω ↦ Metric.continuous_infDist_pt (F ω))
    hy

/-- For a closed-valued Effros-measurable correspondence `F : Ω → Set X` into a separable
pseudometrizable Borel space and a measurable map `y : Ω → X`, the membership locus
`{ω | y ω ∈ F ω}` is measurable. -/
theorem measurableSet_mem_of_isEffrosMeasurable
    {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {F : Ω → Set X} (h_closed : ∀ ω, IsClosed (F ω))
    (hF : IsEffrosMeasurable F)
    {y : Ω → X} (hy : Measurable y) :
    MeasurableSet {ω | y ω ∈ F ω} := by
  have hG : MeasurableSet (SetValuedMap.graph F) := hF.measurableSet_graph h_closed
  have hEq : {ω | y ω ∈ F ω} = (fun ω ↦ (ω, y ω)) ⁻¹' SetValuedMap.graph F := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetValuedMap.mem_graph_iff]
  rw [hEq]
  exact (measurable_id.prodMk hy) hG

/-- **Carathéodory image theorem**: if `F : Ω → Set U` is nonempty, compact-valued, and Effros
measurable into a Polish Borel space `U`, and `h : Ω → U → Y` is a Carathéodory map into a
pseudometrizable Borel space `Y`, then the image correspondence `ω ↦ h ω '' F ω` is nonempty,
compact-valued, and Effros weakly measurable. -/
theorem isEffrosMeasurable_image_caratheodory
    {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω)) :
    (∀ ω, (h ω '' F ω).Nonempty) ∧ (∀ ω, IsCompact (h ω '' F ω)) ∧
      IsEffrosMeasurable (fun ω ↦ h ω '' F ω) := by
  have h_closed : ∀ ω, IsClosed (F ω) := fun ω ↦ (h_compact ω).isClosed
  obtain ⟨f, hf_meas, hf_mem, hf_dense⟩ :=
    (castaingRepresentation_iff_closedEffrosMeas h_ne h_closed).mp hF
  refine ⟨fun ω ↦ (h_ne ω).image (h ω), fun ω ↦ (h_compact ω).image (h_cont ω), ?_⟩
  intro V hV
  have hEq : SetValuedMap.preimage (fun ω ↦ h ω '' F ω) V =
      ⋃ n : ℕ, (fun ω ↦ h ω (f n ω)) ⁻¹' V := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨y, ⟨u, huF, rfl⟩, hyV⟩
      have hopen : IsOpen ((h ω) ⁻¹' V) := hV.preimage (h_cont ω)
      rw [hf_dense ω] at huF
      rcases mem_closure_iff.mp huF ((h ω) ⁻¹' V) hopen hyV with ⟨v, hvV, ⟨n, rfl⟩⟩
      exact ⟨n, hvV⟩
    · rintro ⟨n, hn⟩
      exact ⟨h ω (f n ω), ⟨f n ω, hf_mem n ω, rfl⟩, hn⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦
    measurable_comp_of_caratheodory h_meas h_cont (hf_meas n) hV.measurableSet

/-- For a nonempty compact-valued Effros-measurable correspondence `F : Ω → Set U`, a Carathéodory
map `h : Ω → U → Y` into a separable metrizable Borel space `Y`, and a measurable map `g : Ω → Y`,
the feasibility set `{ω | g ω ∈ h ω '' F ω}` is measurable. -/
theorem measurableSet_mem_image_caratheodory
    {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω))
    {g : Ω → Y} (hg : Measurable g) :
    MeasurableSet {ω | g ω ∈ h ω '' F ω} := by
  obtain ⟨_, h_img_compact, h_img_eff⟩ :=
    isEffrosMeasurable_image_caratheodory h_ne h_compact hF h_meas h_cont
  exact measurableSet_mem_of_isEffrosMeasurable
    (fun ω ↦ (h_img_compact ω).isClosed) h_img_eff hg

/-! ### Section 2: Jankov–von Neumann Measurable Projection and Uniformization -/

/-- **Measurable projection theorem (universal null-measurability)**: the projection `Prod.fst '' R`
of any Borel relation `R : Set (Ω × X)` into a Polish Borel space `X` is `μ`-null-measurable for
every `SFinite` measure `μ` on `Ω`. -/
theorem measurableProjection_analytic_nullMeasurable
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ]
    {R : Set (Ω × X)} (hR : MeasurableSet R) :
    NullMeasurableSet (Prod.fst '' R) μ :=
  hR.nullMeasurableSet_fst_image μ

/-- **Measurable projection theorem (complete measure)**: when `μ` is a complete `SFinite` measure
on `Ω`, the projection `Prod.fst '' R` of any Borel relation `R : Set (Ω × X)` into a Polish Borel
space `X` is measurable. -/
theorem measurableProjection_analytic_of_complete
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    {R : Set (Ω × X)} (hR : MeasurableSet R) :
    MeasurableSet (Prod.fst '' R) :=
  hR.measurableSet_fst_image_of_isComplete μ

/-- **Jankov–von Neumann uniformization (`μ`-a.e. on the projection)**: for any Borel relation
`R : Set (Ω × X)` into a nonempty Polish Borel space `X` and `SFinite` measure `μ`, there exists a
measurable map `u : Ω → X` satisfying `(ω, u ω) ∈ R` for `μ`-almost every `ω ∈ Prod.fst '' R`. -/
theorem jankovVonNeumann_measurableSelection_ae_on_proj
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ]
    {R : Set (Ω × X)} (hR : MeasurableSet R) :
    ∃ u : Ω → X, Measurable u ∧ ∀ᵐ ω ∂μ, (∃ x, (ω, x) ∈ R) → (ω, u ω) ∈ R := by
  let Φ : Ω → Set X := fun ω ↦ {x : X | (ω, x) ∈ R}
  have hG : MeasurableSet (SetValuedMap.graph Φ) := hR
  exact exists_measurable_ae_mem_dom_of_measurableSet_graph μ hG

/-- **Jankov–von Neumann measurable selection (`μ`-a.e.)**: if `R : Set (Ω × X)` is Borel into a
nonempty Polish Borel space `X` and `μ` is `SFinite` with `∀ᵐ ω ∂μ, ∃ x, (ω, x) ∈ R`, then there
exists a measurable selector `u : Ω → X` with `∀ᵐ ω ∂μ, (ω, u ω) ∈ R`. -/
theorem jankovVonNeumann_measurableSelection_ae
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ]
    {R : Set (Ω × X)} (hR : MeasurableSet R)
    (h_ne : ∀ᵐ ω ∂μ, ∃ x, (ω, x) ∈ R) :
    ∃ u : Ω → X, Measurable u ∧ ∀ᵐ ω ∂μ, (ω, u ω) ∈ R := by
  let Φ : Ω → Set X := fun ω ↦ {x : X | (ω, x) ∈ R}
  have hG : MeasurableSet (SetValuedMap.graph Φ) := hR
  exact exists_measurable_ae_mem_of_measurableSet_graph μ hG h_ne

/-- **Jankov–von Neumann uniformization (complete measure, on projection)**: under a complete
`SFinite` measure `μ`, any Borel relation `R : Set (Ω × X)` into a nonempty Polish Borel space
admits a globally measurable map `u : Ω → X` with `(ω, u ω) ∈ R` for every `ω ∈ Prod.fst '' R`. -/
theorem jankovVonNeumann_measurableSelection_on_proj_of_complete
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    {R : Set (Ω × X)} (hR : MeasurableSet R) :
    MeasurableSet (Prod.fst '' R) ∧
      ∃ u : Ω → X, Measurable u ∧ ∀ ω, (∃ x, (ω, x) ∈ R) → (ω, u ω) ∈ R := by
  let Φ : Ω → Set X := fun ω ↦ {x : X | (ω, x) ∈ R}
  have hG : MeasurableSet (SetValuedMap.graph Φ) := hR
  exact ⟨measurableProjection_analytic_of_complete μ hR,
    exists_measurable_mem_dom_of_measurableSet_graph μ hG⟩

/-- **Jankov–von Neumann measurable selection (complete measure, everywhere)**: under a complete
`SFinite` measure `μ`, if `R : Set (Ω × X)` is Borel into a Polish Borel space with
`∀ ω, ∃ x, (ω, x) ∈ R`, then `Prod.fst '' R` is measurable and there exists an everywhere
measurable selector `u : Ω → X` with `∀ ω, (ω, u ω) ∈ R`. -/
theorem jankovVonNeumann_measurableSelection_of_complete
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    {R : Set (Ω × X)} (hR : MeasurableSet R)
    (h_ne : ∀ ω, ∃ x, (ω, x) ∈ R) :
    MeasurableSet (Prod.fst '' R) ∧
      ∃ u : Ω → X, Measurable u ∧ ∀ ω, (ω, u ω) ∈ R := by
  let Φ : Ω → Set X := fun ω ↦ {x : X | (ω, x) ∈ R}
  have hG : MeasurableSet (SetValuedMap.graph Φ) := hR
  obtain ⟨u, hu⟩ :=
    exists_everywhereMeasurableSelection_of_measurableSet_graph μ hG h_ne
  exact ⟨measurableProjection_analytic_of_complete μ hR,
    ⟨u, isEverywhereMeasurableSelection_iff.mp hu⟩⟩

/-! ### Section 3: Aliprantis–Border Measurable Maximum / Argmin & Argmax Selection -/

private lemma sInf_image_eq_iInf_of_dense {U : Type*} [TopologicalSpace U]
    {K : Set U} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    {φ : U → ℝ} (hφ : Continuous φ)
    {s : ℕ → U} (hs_mem : ∀ n, s n ∈ K) (hs_dense : K = closure (Set.range s)) :
    sInf (φ '' K) = ⨅ n : ℕ, φ (s n) := by
  have hImg_compact : IsCompact (φ '' K) := hK_compact.image hφ
  have hBdd_img : BddBelow (φ '' K) := hImg_compact.bddBelow
  have hSub : Set.range (fun n ↦ φ (s n)) ⊆ φ '' K := by
    rintro _ ⟨n, rfl⟩
    exact ⟨s n, hs_mem n, rfl⟩
  have hBdd_range : BddBelow (Set.range (fun n ↦ φ (s n))) := hBdd_img.mono hSub
  apply le_antisymm
  · exact le_ciInf fun n ↦ csInf_le hBdd_img ⟨s n, hs_mem n, rfl⟩
  · refine le_csInf (hK_ne.image φ) ?_
    rintro _ ⟨u, huK, rfl⟩
    have hu_cl : φ u ∈ closure (Set.range (fun n ↦ φ (s n))) := by
      have h1 : φ u ∈ φ '' closure (Set.range s) := ⟨u, hs_dense ▸ huK, rfl⟩
      have h2 : φ '' closure (Set.range s) ⊆ closure (φ '' Set.range s) :=
        image_closure_subset_closure_image hφ
      have h3 : φ '' Set.range s = Set.range (fun n ↦ φ (s n)) := by
        ext y
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      rw [← h3]
      exact h2 h1
    have hSub_ici : Set.range (fun n ↦ φ (s n)) ⊆ Set.Ici (⨅ n : ℕ, φ (s n)) := by
      rintro _ ⟨n, rfl⟩
      exact ciInf_le hBdd_range n
    exact closure_minimal hSub_ici isClosed_Ici hu_cl

/-- **Measurable infimum value function**: for a nonempty compact-valued Effros-measurable
correspondence `F : Ω → Set U` into a Polish Borel space and a Carathéodory integrand
`c : Ω → U → ℝ`, the optimal-value function `ω ↦ sInf (c ω '' F ω)` is measurable. -/
theorem measurable_sInf_caratheodoryIntegrand
    {Ω U : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c) :
    Measurable (fun ω ↦ sInf (c ω '' F ω)) := by
  have h_closed : ∀ ω, IsClosed (F ω) := fun ω ↦ (h_compact ω).isClosed
  obtain ⟨f, hf_meas, hf_mem, hf_dense⟩ :=
    (castaingRepresentation_iff_closedEffrosMeas h_ne h_closed).mp hF
  refine measurable_of_Iio fun r ↦ ?_
  have hEq : (fun ω ↦ sInf (c ω '' F ω)) ⁻¹' Set.Iio r =
      ⋃ n : ℕ, (fun ω ↦ c ω (f n ω)) ⁻¹' Set.Iio r := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
    rw [sInf_image_eq_iInf_of_dense (h_ne ω) (h_compact ω) (hc.continuous_snd ω)
      (fun n ↦ hf_mem n ω) (hf_dense ω)]
    have hBdd : BddBelow (Set.range (fun n ↦ c ω (f n ω))) := by
      refine ((h_compact ω).image (hc.continuous_snd ω)).bddBelow.mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨f n ω, hf_mem n ω, rfl⟩
    exact ciInf_lt_iff hBdd
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ (hc.measurable_comp (hf_meas n)) measurableSet_Iio

private lemma sSup_image_eq_neg_sInf_neg {U : Type*} [TopologicalSpace U]
    {K : Set U} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    {φ : U → ℝ} (hφ : Continuous φ) :
    sSup (φ '' K) = -sInf ((fun u ↦ -φ u) '' K) := by
  obtain ⟨u₀, hu₀K, hu₀max⟩ := hK_compact.exists_isMaxOn hK_ne hφ.continuousOn
  have hBdd_above : BddAbove (φ '' K) := (hK_compact.image hφ).bddAbove
  have hBdd_below : BddBelow ((fun u ↦ -φ u) '' K) := (hK_compact.image hφ.neg).bddBelow
  have hSup : sSup (φ '' K) = φ u₀ := by
    apply le_antisymm
    · refine csSup_le (hK_ne.image φ) ?_
      rintro _ ⟨u, huK, rfl⟩
      exact hu₀max huK
    · exact le_csSup hBdd_above ⟨u₀, hu₀K, rfl⟩
  have hInf : sInf ((fun u ↦ -φ u) '' K) = -φ u₀ := by
    apply le_antisymm
    · exact csInf_le hBdd_below ⟨u₀, hu₀K, rfl⟩
    · refine le_csInf (hK_ne.image (fun u ↦ -φ u)) ?_
      rintro _ ⟨u, huK, rfl⟩
      exact neg_le_neg (hu₀max huK)
  rw [hSup, hInf, neg_neg]

/-- **Measurable supremum value function**: for a nonempty compact-valued Effros-measurable
correspondence `F : Ω → Set U` into a Polish Borel space and a Carathéodory integrand
`c : Ω → U → ℝ`, the optimal-value function `ω ↦ sSup (c ω '' F ω)` is measurable. -/
theorem measurable_sSup_caratheodoryIntegrand
    {Ω U : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c) :
    Measurable (fun ω ↦ sSup (c ω '' F ω)) := by
  have hEq : (fun ω ↦ sSup (c ω '' F ω)) = fun ω ↦ -sInf ((fun u ↦ -c ω u) '' F ω) := by
    funext ω
    exact sSup_image_eq_neg_sInf_neg (h_ne ω) (h_compact ω) (hc.continuous_snd ω)
  rw [hEq]
  exact (measurable_sInf_caratheodoryIntegrand h_ne h_compact hF hc.neg).neg

private lemma isMinOn_iff_eq_sInf {U : Type*} [TopologicalSpace U]
    {K : Set U} (hK_compact : IsCompact K) {φ : U → ℝ} (hφ : Continuous φ)
    {u : U} (hu : u ∈ K) :
    IsMinOn φ K u ↔ φ u = sInf (φ '' K) := by
  have hBdd : BddBelow (φ '' K) := (hK_compact.image hφ).bddBelow
  constructor
  · intro hmin
    apply le_antisymm
    · refine le_csInf ⟨φ u, u, hu, rfl⟩ ?_
      rintro _ ⟨v, hvK, rfl⟩
      exact hmin hvK
    · exact csInf_le hBdd ⟨u, hu, rfl⟩
  · intro heq v hvK
    rw [heq]
    exact csInf_le hBdd ⟨v, hvK, rfl⟩

private lemma isMaxOn_iff_eq_sSup {U : Type*} [TopologicalSpace U]
    {K : Set U} (hK_compact : IsCompact K) {φ : U → ℝ} (hφ : Continuous φ)
    {u : U} (hu : u ∈ K) :
    IsMaxOn φ K u ↔ φ u = sSup (φ '' K) := by
  have hBdd : BddAbove (φ '' K) := (hK_compact.image hφ).bddAbove
  constructor
  · intro hmax
    apply le_antisymm
    · exact le_csSup hBdd ⟨u, hu, rfl⟩
    · refine csSup_le ⟨φ u, u, hu, rfl⟩ ?_
      rintro _ ⟨v, hvK, rfl⟩
      exact hmax hvK
  · intro heq v hvK
    rw [heq]
    exact le_csSup hBdd ⟨v, hvK, rfl⟩

private lemma measurableSet_preimage_argmin_of_isClosed
    {Ω U : Type*} [MeasurableSpace Ω] [MetricSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_compact : ∀ ω, IsCompact (F ω))
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c)
    (hv_meas : Measurable (fun ω ↦ sInf (c ω '' F ω)))
    {f : ℕ → Ω → U} (hf_meas : ∀ n, Measurable (f n)) (hf_mem : ∀ n ω, f n ω ∈ F ω)
    (hf_dense : ∀ ω, F ω = closure (Set.range (fun n ↦ f n ω)))
    {C : Set U} (hC : IsClosed C) :
    MeasurableSet (SetValuedMap.preimage (fun ω ↦ {u ∈ F ω | IsMinOn (c ω) (F ω) u}) C) := by
  let M : Ω → Set U := fun ω ↦ {u ∈ F ω | IsMinOn (c ω) (F ω) u}
  let v : Ω → ℝ := fun ω ↦ sInf (c ω '' F ω)
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · rw [SetValuedMap.preimage_empty]
    exact MeasurableSet.empty
  · have hChar : SetValuedMap.preimage M C =
        ⋂ k : ℕ, ⋃ n : ℕ,
          ({ω | Metric.infDist (f n ω) C < 1 / ((k : ℝ) + 1)} ∩
            {ω | c ω (f n ω) < v ω + 1 / ((k : ℝ) + 1)}) := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, huM, huC⟩ k
        have huF : u ∈ F ω := huM.1
        have hcu : c ω u = v ω :=
          (isMinOn_iff_eq_sInf (h_compact ω) (hc.continuous_snd ω) huF).mp huM.2
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        let G : Set U := {z : U | Metric.infDist z C < 1 / ((k : ℝ) + 1)} ∩
          {z : U | c ω z < v ω + 1 / ((k : ℝ) + 1)}
        have hG_open : IsOpen G :=
          (isOpen_Iio.preimage (Metric.continuous_infDist_pt C)).inter
            (isOpen_Iio.preimage (hc.continuous_snd ω))
        have huG : u ∈ G := by
          simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine ⟨?_, ?_⟩
          · rw [Metric.infDist_zero_of_mem huC]; exact hpos
          · linarith
        rw [hf_dense ω] at huF
        rcases mem_closure_iff.mp huF G hG_open huG with ⟨z, hzG, ⟨n, rfl⟩⟩
        exact ⟨n, hzG.1, hzG.2⟩
      · intro hall
        choose idx hidx_dist hidx_c using hall
        have hseq_mem : ∀ k : ℕ, f (idx k) ω ∈ F ω := fun k ↦ hf_mem (idx k) ω
        obtain ⟨u, huF, φ, hφ_mono, hφ_lim⟩ := (h_compact ω).isSeqCompact hseq_mem
        have hdist_lim : Tendsto (fun k ↦ Metric.infDist (f (idx (φ k)) ω) C)
            atTop (𝓝 (Metric.infDist u C)) :=
          ((Metric.continuous_infDist_pt C).tendsto u).comp hφ_lim
        have hzero_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        have hinf_le : Metric.infDist u C ≤ 0 :=
          le_of_tendsto_of_tendsto hdist_lim hzero_lim
            (Filter.Eventually.of_forall fun k ↦ (hidx_dist (φ k)).le)
        have hinf_eq : Metric.infDist u C = 0 := le_antisymm hinf_le Metric.infDist_nonneg
        have huC : u ∈ C := (hC.mem_iff_infDist_zero hC_ne).mpr hinf_eq
        have hc_lim : Tendsto (fun k ↦ c ω (f (idx (φ k)) ω)) atTop (𝓝 (c ω u)) :=
          ((hc.continuous_snd ω).tendsto u).comp hφ_lim
        have hv_lim : Tendsto (fun k : ℕ ↦ v ω + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (v ω)) := by
          simpa using tendsto_const_nhds.add hzero_lim
        have hcu_le : c ω u ≤ v ω :=
          le_of_tendsto_of_tendsto hc_lim hv_lim
            (Filter.Eventually.of_forall fun k ↦ (hidx_c (φ k)).le)
        have hcu_ge : v ω ≤ c ω u :=
          csInf_le ((h_compact ω).image (hc.continuous_snd ω)).bddBelow ⟨u, huF, rfl⟩
        have hcu_eq : c ω u = v ω := le_antisymm hcu_le hcu_ge
        refine ⟨u, ⟨huF, ?_⟩, huC⟩
        exact (isMinOn_iff_eq_sInf (h_compact ω) (hc.continuous_snd ω) huF).mpr hcu_eq
    rw [hChar]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_
    · exact ((Metric.continuous_infDist_pt C).measurable.comp (hf_meas n)) measurableSet_Iio
    · exact measurableSet_lt (hc.measurable_comp (hf_meas n)) (hv_meas.add measurable_const)

/-- **Aliprantis–Border measurable argmin correspondence**: for a nonempty compact-valued
Effros-measurable correspondence `F : Ω → Set U` into a Polish Borel space and a Carathéodory
integrand `c : Ω → U → ℝ`, the argmin correspondence `ω ↦ {u ∈ F ω | IsMinOn (c ω) (F ω) u}` is
nonempty, compact-valued, and Effros weakly measurable. -/
theorem isEffrosMeasurable_argmin_caratheodoryIntegrand
    {Ω U : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c) :
    (∀ ω, {u ∈ F ω | IsMinOn (c ω) (F ω) u}.Nonempty) ∧
    (∀ ω, IsCompact {u ∈ F ω | IsMinOn (c ω) (F ω) u}) ∧
    IsEffrosMeasurable (fun ω ↦ {u ∈ F ω | IsMinOn (c ω) (F ω) u}) := by
  let _ : MetricSpace U := TopologicalSpace.metrizableSpaceMetric U
  let M : Ω → Set U := fun ω ↦ {u ∈ F ω | IsMinOn (c ω) (F ω) u}
  let v : Ω → ℝ := fun ω ↦ sInf (c ω '' F ω)
  have hv_meas : Measurable v := measurable_sInf_caratheodoryIntegrand h_ne h_compact hF hc
  have hM_ne : ∀ ω, (M ω).Nonempty := by
    intro ω
    obtain ⟨u, huF, hmin⟩ :=
      (h_compact ω).exists_isMinOn (h_ne ω) (hc.continuous_snd ω).continuousOn
    exact ⟨u, huF, hmin⟩
  have hM_eq : ∀ ω, M ω = F ω ∩ (c ω) ⁻¹' {v ω} := by
    intro ω
    ext u
    simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_congr_right fun huF ↦
      isMinOn_iff_eq_sInf (h_compact ω) (hc.continuous_snd ω) huF
  have hM_compact : ∀ ω, IsCompact (M ω) := by
    intro ω
    rw [hM_eq ω]
    exact (h_compact ω).inter_right (isClosed_singleton.preimage (hc.continuous_snd ω))
  have h_closed : ∀ ω, IsClosed (F ω) := fun ω ↦ (h_compact ω).isClosed
  obtain ⟨f, hf_meas, hf_mem, hf_dense⟩ :=
    (castaingRepresentation_iff_closedEffrosMeas h_ne h_closed).mp hF
  refine ⟨hM_ne, hM_compact, fun W hW ↦ ?_⟩
  obtain ⟨C, hC_closed, _, hW_eq, _⟩ := hW.exists_iUnion_isClosed
  rw [← hW_eq, SetValuedMap.preimage_iUnion]
  exact MeasurableSet.iUnion fun m ↦
    measurableSet_preimage_argmin_of_isClosed
      h_compact hc hv_meas hf_meas hf_mem hf_dense (hC_closed m)

/-- **Aliprantis–Border measurable argmax correspondence**: for a nonempty compact-valued
Effros-measurable correspondence `F : Ω → Set U` into a Polish Borel space and a Carathéodory
integrand `c : Ω → U → ℝ`, the argmax correspondence `ω ↦ {u ∈ F ω | IsMaxOn (c ω) (F ω) u}` is
nonempty, compact-valued, and Effros weakly measurable. -/
theorem isEffrosMeasurable_argmax_caratheodoryIntegrand
    {Ω U : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c) :
    (∀ ω, {u ∈ F ω | IsMaxOn (c ω) (F ω) u}.Nonempty) ∧
    (∀ ω, IsCompact {u ∈ F ω | IsMaxOn (c ω) (F ω) u}) ∧
    IsEffrosMeasurable (fun ω ↦ {u ∈ F ω | IsMaxOn (c ω) (F ω) u}) := by
  have hEq : ∀ ω, {u ∈ F ω | IsMaxOn (c ω) (F ω) u} =
      {u ∈ F ω | IsMinOn (fun z ↦ -c ω z) (F ω) u} := by
    intro ω
    ext u
    simp only [Set.mem_ofPred_eq, isMaxOn_iff, isMinOn_iff, neg_le_neg_iff]
  simp only [hEq]
  exact isEffrosMeasurable_argmin_caratheodoryIntegrand h_ne h_compact hF hc.neg

/-- **Aliprantis–Border measurable argmin selection theorem**: for a nonempty compact-valued
Effros-measurable correspondence `F : Ω → Set U` into a Polish Borel space and a Carathéodory
integrand `c : Ω → U → ℝ`, there exists an everywhere measurable selector `u : Ω → U` achieving
`sInf (c ω '' F ω)` on `F ω` for every `ω`. -/
theorem measurableArgmin_caratheodoryIntegrand_exists
    {Ω U : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c) :
    ∃ u : Ω → U, Measurable u ∧
      ∀ ω, u ω ∈ F ω ∧ IsMinOn (c ω) (F ω) (u ω) ∧ c ω (u ω) = sInf (c ω '' F ω) := by
  obtain ⟨hM_ne, hM_compact, hM_eff⟩ :=
    isEffrosMeasurable_argmin_caratheodoryIntegrand h_ne h_compact hF hc
  obtain ⟨u, hu⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      hM_ne (fun ω ↦ (hM_compact ω).isClosed) hM_eff
  obtain ⟨hu_meas, hu_mem⟩ := isEverywhereMeasurableSelection_iff.mp hu
  refine ⟨u, hu_meas, fun ω ↦ ?_⟩
  obtain ⟨huF, hmin⟩ := hu_mem ω
  exact ⟨huF, hmin, (isMinOn_iff_eq_sInf (h_compact ω) (hc.continuous_snd ω) huF).mp hmin⟩

/-- **Aliprantis–Border measurable argmax selection theorem**: for a nonempty compact-valued
Effros-measurable correspondence `F : Ω → Set U` into a Polish Borel space and a Carathéodory
integrand `c : Ω → U → ℝ`, there exists an everywhere measurable selector `u : Ω → U` achieving
`sSup (c ω '' F ω)` on `F ω` for every `ω`. -/
theorem measurableArgmax_caratheodoryIntegrand_exists
    {Ω U : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {c : Ω → U → ℝ} (hc : IsCaratheodoryIntegrand c) :
    ∃ u : Ω → U, Measurable u ∧
      ∀ ω, u ω ∈ F ω ∧ IsMaxOn (c ω) (F ω) (u ω) ∧ c ω (u ω) = sSup (c ω '' F ω) := by
  obtain ⟨hM_ne, hM_compact, hM_eff⟩ :=
    isEffrosMeasurable_argmax_caratheodoryIntegrand h_ne h_compact hF hc
  obtain ⟨u, hu⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      hM_ne (fun ω ↦ (hM_compact ω).isClosed) hM_eff
  obtain ⟨hu_meas, hu_mem⟩ := isEverywhereMeasurableSelection_iff.mp hu
  refine ⟨u, hu_meas, fun ω ↦ ?_⟩
  obtain ⟨huF, hmax⟩ := hu_mem ω
  exact ⟨huF, hmax, (isMaxOn_iff_eq_sSup (h_compact ω) (hc.continuous_snd ω) huF).mp hmax⟩

/-! ### Section 4: Filippov's Implicit Measurable-Control Selection Lemma -/

private lemma isCaratheodoryIntegrand_dist_comp
    {Ω U Y : Type*} [MeasurableSpace Ω] [TopologicalSpace U]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {h : Ω → U → Y} (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω)) {g : Ω → Y} (hg : Measurable g) :
    IsCaratheodoryIntegrand (fun ω u ↦ dist (h ω u) (g ω)) := by
  rw [isCaratheodoryIntegrand_iff]
  exact ⟨fun u ↦ (h_meas u).dist hg, fun ω ↦ (h_cont ω).dist continuous_const⟩

/-- The implicit solution-fiber correspondence `ω ↦ {u ∈ F ω | h ω u = g ω}` is nonempty,
compact-valued, and Effros weakly measurable whenever `g ω ∈ h ω '' F ω` everywhere. -/
theorem isEffrosMeasurable_filippovFiber
    {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω))
    {g : Ω → Y} (hg : Measurable g)
    (h_feas : ∀ ω, g ω ∈ h ω '' F ω) :
    (∀ ω, {u ∈ F ω | h ω u = g ω}.Nonempty) ∧
    (∀ ω, IsCompact {u ∈ F ω | h ω u = g ω}) ∧
    IsEffrosMeasurable (fun ω ↦ {u ∈ F ω | h ω u = g ω}) := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let c : Ω → U → ℝ := fun ω u ↦ dist (h ω u) (g ω)
  have hc : IsCaratheodoryIntegrand c := isCaratheodoryIntegrand_dist_comp h_meas h_cont hg
  have hEq : ∀ ω, {u ∈ F ω | h ω u = g ω} = {u ∈ F ω | IsMinOn (c ω) (F ω) u} := by
    intro ω
    ext u
    simp only [Set.mem_ofPred_eq, isMinOn_iff, c]
    constructor
    · rintro ⟨huF, heq⟩
      exact ⟨huF, fun v _ ↦ by rw [heq, dist_self]; exact dist_nonneg⟩
    · rintro ⟨huF, hmin⟩
      obtain ⟨v, hvF, hvg⟩ := h_feas ω
      have hle : dist (h ω u) (g ω) ≤ 0 := by
        have := hmin v hvF
        rwa [hvg, dist_self] at this
      exact ⟨huF, dist_eq_zero.mp (le_antisymm hle dist_nonneg)⟩
  simp only [hEq]
  exact isEffrosMeasurable_argmin_caratheodoryIntegrand h_ne h_compact hF hc

/-- **Filippov's implicit measurable-control selection lemma**: given a nonempty compact-valued
Effros-measurable control correspondence `F : Ω → Set U` into a Polish Borel space, a Carathéodory
dynamics map `h : Ω → U → Y` into a separable metrizable Borel space `Y`, and a measurable target
`g : Ω → Y` satisfying `∀ ω, g ω ∈ h ω '' F ω`, there exists an everywhere measurable control
`u : Ω → U` such that `∀ ω, u ω ∈ F ω ∧ g ω = h ω (u ω)`. -/
theorem filippovImplicitLemma_compactControl_select
    {Ω U Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω))
    {g : Ω → Y} (hg : Measurable g)
    (h_feas : ∀ ω, g ω ∈ h ω '' F ω) :
    ∃ u : Ω → U, Measurable u ∧ ∀ ω, u ω ∈ F ω ∧ g ω = h ω (u ω) := by
  obtain ⟨hFib_ne, hFib_compact, hFib_eff⟩ :=
    isEffrosMeasurable_filippovFiber h_ne h_compact hF h_meas h_cont hg h_feas
  obtain ⟨u, hu⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      hFib_ne (fun ω ↦ (hFib_compact ω).isClosed) hFib_eff
  obtain ⟨hu_meas, hu_mem⟩ := isEverywhereMeasurableSelection_iff.mp hu
  exact ⟨u, hu_meas, fun ω ↦ ⟨(hu_mem ω).1, (hu_mem ω).2.symm⟩⟩

/-- **Filippov's implicit measurable-control selection lemma (`μ`-a.e., no completeness required)**:
if `g ω ∈ h ω '' F ω` holds `μ`-almost everywhere for an arbitrary measure `μ` on `Ω`, there exists
a globally measurable control `u : Ω → U` with `∀ ω, u ω ∈ F ω` everywhere and
`∀ᵐ ω ∂μ, g ω = h ω (u ω)`. -/
theorem filippovImplicitLemma_ae_compactControl_select
    {Ω U Y : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Ω → Set U} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_compact : ∀ ω, IsCompact (F ω)) (hF : IsEffrosMeasurable F)
    {h : Ω → U → Y}
    (h_meas : ∀ u : U, Measurable (fun ω ↦ h ω u))
    (h_cont : ∀ ω : Ω, Continuous (h ω))
    {g : Ω → Y} (hg : Measurable g)
    (h_feas : ∀ᵐ ω ∂μ, g ω ∈ h ω '' F ω) :
    ∃ u : Ω → U, Measurable u ∧ (∀ ω, u ω ∈ F ω) ∧ ∀ᵐ ω ∂μ, g ω = h ω (u ω) := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let c : Ω → U → ℝ := fun ω u ↦ dist (h ω u) (g ω)
  have hc : IsCaratheodoryIntegrand c := isCaratheodoryIntegrand_dist_comp h_meas h_cont hg
  obtain ⟨u, hu_meas, hu_opt⟩ :=
    measurableArgmin_caratheodoryIntegrand_exists h_ne h_compact hF hc
  refine ⟨u, hu_meas, fun ω ↦ (hu_opt ω).1, ?_⟩
  filter_upwards [h_feas] with ω hω
  obtain ⟨v, hvF, hvg⟩ := hω
  have hle : dist (h ω (u ω)) (g ω) ≤ 0 := by
    have hmin := (hu_opt ω).2.1 hvF
    dsimp [c] at hmin
    rwa [hvg, dist_self] at hmin
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-! ### Section 5: Non-Degenerate Positive & Negative Witnesses -/

/- Non-degenerate positive witness for `measurableArgmin_caratheodoryIntegrand_exists`: on the
moving compact interval `F ω = [-|ω| - 1, |ω| + 1]` and the genuinely two-variable Carathéodory
integrand `c ω u = (u - ω / 2) ^ 2 + ω`, there exists a measurable minimizer `u : ℝ → ℝ` with
`u 0 ≠ u 2`. -/
private theorem exists_measurableArgmin_nondegenerate_witness :
    let F : ℝ → Set ℝ := fun ω ↦ Set.Icc (-|ω| - 1) (|ω| + 1)
    let c : ℝ → ℝ → ℝ := fun ω u ↦ (u - ω / 2) ^ 2 + ω
    (∀ ω, (F ω).Nonempty) ∧ (∀ ω, IsCompact (F ω)) ∧
    IsEffrosMeasurable F ∧ IsCaratheodoryIntegrand c ∧
    c 2 0 ≠ c 0 0 ∧ c 2 0 ≠ c 2 1 ∧
    ∃ u : ℝ → ℝ, Measurable u ∧ u 0 ≠ u 2 ∧
      ∀ ω, u ω ∈ F ω ∧ IsMinOn (c ω) (F ω) (u ω) ∧ c ω (u ω) = sInf (c ω '' F ω) := by
  let F : ℝ → Set ℝ := fun ω ↦ Set.Icc (-|ω| - 1) (|ω| + 1)
  let c : ℝ → ℝ → ℝ := fun ω u ↦ (u - ω / 2) ^ 2 + ω
  have hle : ∀ ω : ℝ, -|ω| - 1 ≤ |ω| + 1 := fun ω ↦ by linarith [abs_nonneg ω]
  have h_ne : ∀ ω, (F ω).Nonempty := fun ω ↦ Set.nonempty_Icc.mpr (hle ω)
  have h_compact : ∀ ω, IsCompact (F ω) := fun _ ↦ isCompact_Icc
  have hF : IsEffrosMeasurable F :=
    isEffrosMeasurable_Icc
      (continuous_abs.neg.sub continuous_const).measurable
      (continuous_abs.add continuous_const).measurable
      hle
  have hc : IsCaratheodoryIntegrand c := by
    rw [isCaratheodoryIntegrand_iff]
    refine ⟨fun u ↦ ?_, fun ω ↦ ?_⟩
    · exact (((continuous_const.sub (continuous_id.div_const 2)).pow 2).add
        continuous_id).measurable
    · exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
  obtain ⟨u, hu_meas, hu_opt⟩ :=
    measurableArgmin_caratheodoryIntegrand_exists h_ne h_compact hF hc
  have hu_eq : ∀ ω, u ω = ω / 2 := by
    intro ω
    have hmem : ω / 2 ∈ F ω := by
      refine ⟨?_, ?_⟩
      · linarith [neg_abs_le ω, abs_nonneg ω]
      · linarith [le_abs_self ω, abs_nonneg ω]
    have hmin : c ω (u ω) ≤ c ω (ω / 2) := (hu_opt ω).2.1 hmem
    have hsq : (u ω - ω / 2) ^ 2 ≤ 0 := by
      dsimp [c] at hmin
      linarith
    have hzero : u ω - ω / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  refine ⟨h_ne, h_compact, hF, hc, ?_, ?_, u, hu_meas, ?_, hu_opt⟩
  · dsimp [c]; norm_num
  · dsimp [c]; norm_num
  · rw [hu_eq 0, hu_eq 2]; norm_num

/- Sharp negative witness showing that compactness of the correspondence values cannot be dropped
in the Aliprantis–Border measurable argmin theorem: on the open interval `F ω = (0, 1)` with the
Carathéodory integrand `c ω u = u`, no selector (measurable or otherwise) attains a minimum. -/
private theorem not_exists_argmin_openInterval_witness :
    let F : ℝ → Set ℝ := fun _ ↦ Set.Ioo (0 : ℝ) 1
    let c : ℝ → ℝ → ℝ := fun _ u ↦ u
    (∀ ω, (F ω).Nonempty) ∧
    IsEffrosMeasurable F ∧
    IsCaratheodoryIntegrand c ∧
    ¬ ∃ u : ℝ → ℝ, ∀ ω, u ω ∈ F ω ∧ IsMinOn (c ω) (F ω) (u ω) := by
  refine ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩,
    isEffrosMeasurable_const _,
    isCaratheodoryIntegrand_snd continuous_id, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨⟨hpos, hlt1⟩, hmin⟩ := hu 0
  have hhalf_mem : u 0 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle : u 0 ≤ u 0 / 2 := hmin hhalf_mem
  linarith

/- Non-degenerate positive witness for `filippovImplicitLemma_compactControl_select`: solving
`u ω ^ 2 + ω = ω + (|ω| / 2) ^ 2` with `u ω ∈ [-|ω| - 1, |ω| + 1]` via a measurable control
`u : ℝ → ℝ` with `u 0 ≠ u 2`. -/
private theorem exists_filippovImplicit_nondegenerate_witness :
    let F : ℝ → Set ℝ := fun ω ↦ Set.Icc (-|ω| - 1) (|ω| + 1)
    let h : ℝ → ℝ → ℝ := fun ω u ↦ u ^ 2 + ω
    let g : ℝ → ℝ := fun ω ↦ ω + (|ω| / 2) ^ 2
    ∃ u : ℝ → ℝ, Measurable u ∧ u 0 ≠ u 2 ∧ ∀ ω, u ω ∈ F ω ∧ g ω = h ω (u ω) := by
  let F : ℝ → Set ℝ := fun ω ↦ Set.Icc (-|ω| - 1) (|ω| + 1)
  let h : ℝ → ℝ → ℝ := fun ω u ↦ u ^ 2 + ω
  let g : ℝ → ℝ := fun ω ↦ ω + (|ω| / 2) ^ 2
  have hle : ∀ ω : ℝ, -|ω| - 1 ≤ |ω| + 1 := fun ω ↦ by linarith [abs_nonneg ω]
  have h_ne : ∀ ω, (F ω).Nonempty := fun ω ↦ Set.nonempty_Icc.mpr (hle ω)
  have h_compact : ∀ ω, IsCompact (F ω) := fun _ ↦ isCompact_Icc
  have hF : IsEffrosMeasurable F :=
    isEffrosMeasurable_Icc
      (continuous_abs.neg.sub continuous_const).measurable
      (continuous_abs.add continuous_const).measurable
      hle
  have h_meas : ∀ u : ℝ, Measurable (fun ω ↦ h ω u) := fun _ ↦
    measurable_const.add measurable_id
  have h_cont : ∀ ω : ℝ, Continuous (h ω) := fun _ ↦
    (continuous_pow 2).add continuous_const
  have hg : Measurable g :=
    measurable_id.add (((continuous_abs.div_const 2).pow 2).measurable)
  have h_feas : ∀ ω, g ω ∈ h ω '' F ω := by
    intro ω
    refine ⟨|ω| / 2, ⟨?_, ?_⟩, ?_⟩
    · linarith [abs_nonneg ω]
    · linarith [abs_nonneg ω]
    · dsimp [h, g]; ring
  obtain ⟨u, hu_meas, hu_eq⟩ :=
    filippovImplicitLemma_compactControl_select h_ne h_compact hF h_meas h_cont hg h_feas
  refine ⟨u, hu_meas, ?_, hu_eq⟩
  intro h02
  have h0 : (u 0) ^ 2 = 0 := by
    have := (hu_eq 0).2
    dsimp [h, g] at this
    norm_num at this
    linarith
  have h2 : (u 2) ^ 2 = 1 := by
    have := (hu_eq 2).2
    dsimp [h, g] at this
    norm_num at this
    linarith
  rw [h02] at h0
  linarith

end PaperLib.MeasureTheory.Selection
