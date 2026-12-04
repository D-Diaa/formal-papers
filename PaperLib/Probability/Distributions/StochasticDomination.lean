module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# First-Order Stochastic Domination

This file develops the theory of first-order stochastic domination for random variables valued in an
arbitrary preordered space `(α, ≤)` defined on possibly different measure spaces `(Ω₁, μ)` and
`(Ω₂, ν)`.

A random variable `Y : Ω₁ → α` under `μ` first-order stochastically dominates `Z : Ω₂ → α` under `ν`
if every closed upper ray has at least as much measure under `Y` as under `Z`:
`∀ x : α, ν {ω | x ≤ Z ω} ≤ μ {ω | x ≤ Y ω}`.

We establish preorder laws (reflexivity, transitivity), the almost-everywhere coupling implication,
invariance under almost-everywhere equality, pushforward and real-valued measure characterizations,
stability under Galois-connected and general monotone transformations (on both second-countable
order topologies such as `ℝ` and well-ordered spaces such as `ℕ` and `WithTop ℕ`), affine shift and
nonnegative scaling laws, strict upper-tail domination, and the Lebesgue expectation inequality for
`WithTop ℕ`-valued and `ℕ`-valued random variables via the tail-sum formula. All results are proved
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.StochasticallyDominates`: first-order stochastic domination predicate
  `∀ x : α, ν {ω | x ≤ Z ω} ≤ μ {ω | x ≤ Y ω}`, with unfolding API `stochasticallyDominates_def`,
  `stochasticallyDominates_iff`, and `StochasticallyDominates.measure_ge_le`.
* `ProbabilityTheory.StochasticallyDominates.refl`,
  `ProbabilityTheory.StochasticallyDominates.trans`,
  `ProbabilityTheory.StochasticallyDominates.of_ae_le`,
  `ProbabilityTheory.StochasticallyDominates.of_le`,
  `ProbabilityTheory.StochasticallyDominates.congr_ae`: preorder, coupling, and congruence laws.
* `ProbabilityTheory.StochasticallyDominates.measure_map_Ici`,
  `ProbabilityTheory.stochasticallyDominates_iff_measure_map_Ici`,
  `ProbabilityTheory.stochasticallyDominates_iff_measureReal`,
  `ProbabilityTheory.StochasticallyDominates.measureReal_ge_le`,
  `ProbabilityTheory.StochasticallyDominates.of_measure_ge_real`,
  `ProbabilityTheory.StochasticallyDominates.measure_lt_ge`: pushforward, real-valued measure, and
  strict lower-tail characterizations.
* `ProbabilityTheory.StochasticallyDominates.comp_galoisConnection`,
  `ProbabilityTheory.StochasticallyDominates.comp_orderIso`,
  `ProbabilityTheory.StochasticallyDominates.comp_monotone`,
  `ProbabilityTheory.StochasticallyDominates.comp_monotone_of_wellFoundedLT`,
  `ProbabilityTheory.StochasticallyDominates.add_const`,
  `ProbabilityTheory.StochasticallyDominates.add_const_nat`,
  `ProbabilityTheory.StochasticallyDominates.add_const_withTop_nat`,
  `ProbabilityTheory.StochasticallyDominates.mul_const`,
  `ProbabilityTheory.StochasticallyDominates.mul_const_nat`,
  `ProbabilityTheory.StochasticallyDominates.mul_const_withTop_nat`: stability under monotone maps,
  shifts, and nonnegative scalings.
* `ProbabilityTheory.StochasticallyDominates.measure_gt_le`,
  `ProbabilityTheory.StochasticallyDominates.measure_gt_le_nat`,
  `ProbabilityTheory.StochasticallyDominates.measure_gt_le_real`,
  `ProbabilityTheory.StochasticallyDominates.lintegral_toENNReal_le`,
  `ProbabilityTheory.StochasticallyDominates.lintegral_coe_le`: strict upper-tail bounds and
  extended-natural / natural Lebesgue expectation comparison.
* `ProbabilityTheory.stochasticallyDominates_dirac_iff`,
  `ProbabilityTheory.witness_stochasticallyDominates_twoPoint`: Dirac characterization and explicit
  non-degenerate two-point strict domination witness.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Definition and unfolding API -/

/-- **First-order stochastic domination.** A random variable `Y : Ω₁ → α` under `μ` stochastically
dominates `Z : Ω₂ → α` under `ν` if for every threshold `x : α`, the upper-tail measure
`ν {ω | x ≤ Z ω}` is bounded above by `μ {ω | x ≤ Y ω}`. -/
def StochasticallyDominates {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Preorder α] (μ : Measure Ω₁) (ν : Measure Ω₂) (Y : Ω₁ → α) (Z : Ω₂ → α) : Prop :=
  ∀ x : α, ν {ω | x ≤ Z ω} ≤ μ {ω | x ≤ Y ω}

/-- Definitional expansion of `StochasticallyDominates`. -/
theorem stochasticallyDominates_def {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Preorder α] (μ : Measure Ω₁) (ν : Measure Ω₂) (Y : Ω₁ → α) (Z : Ω₂ → α) :
    StochasticallyDominates μ ν Y Z = ∀ x : α, ν {ω | x ≤ Z ω} ≤ μ {ω | x ≤ Y ω} :=
  (rfl)

/-- Characterization of `StochasticallyDominates` by closed upper-tail inequalities. -/
@[simp]
theorem stochasticallyDominates_iff {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Preorder α] (μ : Measure Ω₁) (ν : Measure Ω₂) (Y : Ω₁ → α) (Z : Ω₂ → α) :
    StochasticallyDominates μ ν Y Z ↔ ∀ x : α, ν {ω | x ≤ Z ω} ≤ μ {ω | x ≤ Y ω} :=
  Iff.rfl

/-- Pointwise upper-tail bound extracted from `StochasticallyDominates`. -/
theorem StochasticallyDominates.measure_ge_le {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → α}
    {Z : Ω₂ → α} (h : StochasticallyDominates μ ν Y Z) (x : α) :
    ν {ω | x ≤ Z ω} ≤ μ {ω | x ≤ Y ω} :=
  h x

/-! ### Preorder, coupling, and congruence properties -/

/-- Reflexivity of first-order stochastic domination. -/
theorem StochasticallyDominates.refl {Ω α : Type*} [MeasurableSpace Ω] [Preorder α]
    (μ : Measure Ω) (Y : Ω → α) : StochasticallyDominates μ μ Y Y :=
  fun _ ↦ le_rfl

/-- Transitivity of first-order stochastic domination across three measure spaces. -/
theorem StochasticallyDominates.trans {Ω₁ Ω₂ Ω₃ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [Preorder α]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    {X : Ω₁ → α} {Y : Ω₂ → α} {Z : Ω₃ → α}
    (hXY : StochasticallyDominates μ₁ μ₂ X Y) (hYZ : StochasticallyDominates μ₂ μ₃ Y Z) :
    StochasticallyDominates μ₁ μ₃ X Z :=
  fun x ↦ (hYZ x).trans (hXY x)

/-- Coupling implication: if `Z ≤ᵐ[μ] Y` on a common measure space, then `Y` stochastically
dominates `Z` under `μ`. -/
theorem StochasticallyDominates.of_ae_le {Ω α : Type*} [MeasurableSpace Ω] [Preorder α]
    {μ : Measure Ω} {Y Z : Ω → α} (h : Z ≤ᵐ[μ] Y) : StochasticallyDominates μ μ Y Z := by
  intro x
  refine measure_mono_ae ?_
  filter_upwards [h] with ω hω hxZ
  exact hxZ.trans hω

/-- Pointwise dominance `∀ ω, Z ω ≤ Y ω` implies stochastic domination under any measure `μ`. -/
theorem StochasticallyDominates.of_le {Ω α : Type*} [MeasurableSpace Ω] [Preorder α]
    {μ : Measure Ω} {Y Z : Ω → α} (h : ∀ ω, Z ω ≤ Y ω) : StochasticallyDominates μ μ Y Z :=
  StochasticallyDominates.of_ae_le (Eventually.of_forall h)

/-- First-order stochastic domination is invariant under almost-everywhere equality. -/
theorem StochasticallyDominates.congr_ae {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y Y' : Ω₁ → α} {Z Z' : Ω₂ → α} (h : StochasticallyDominates μ ν Y Z)
    (hY : Y =ᵐ[μ] Y') (hZ : Z =ᵐ[ν] Z') : StochasticallyDominates μ ν Y' Z' := by
  intro x
  have h1 : ν {ω | x ≤ Z' ω} = ν {ω | x ≤ Z ω} := by
    refine measure_congr ?_
    filter_upwards [hZ] with ω hω
    simp [hω]
  have h2 : μ {ω | x ≤ Y ω} = μ {ω | x ≤ Y' ω} := by
    refine measure_congr ?_
    filter_upwards [hY] with ω hω
    simp [hω]
  rw [h1, ← h2]
  exact h x

/-! ### Pushforward, real-valued measure, and strict lower-tail characterizations -/

/-- Pushforward upper-ray inequality: if `Y` stochastically dominates `Z` and both are
a.e.-measurable, then `(ν.map Z) (Set.Ici x) ≤ (μ.map Y) (Set.Ici x)` for every measurable upper
ray `Set.Ici x`. -/
theorem StochasticallyDominates.measure_map_Ici {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → α} {Z : Ω₂ → α} (h : StochasticallyDominates μ ν Y Z)
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z ν) {x : α} (hx : MeasurableSet (Set.Ici x)) :
    (ν.map Z) (Set.Ici x) ≤ (μ.map Y) (Set.Ici x) := by
  rw [Measure.map_apply_of_aemeasurable hZ hx, Measure.map_apply_of_aemeasurable hY hx]
  exact h x

/-- Characterization of first-order stochastic domination via pushforward measures on closed upper
rays `Set.Ici x`. -/
theorem stochasticallyDominates_iff_measure_map_Ici {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → α} {Z : Ω₂ → α} (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z ν)
    (hIci : ∀ x : α, MeasurableSet (Set.Ici x)) :
    StochasticallyDominates μ ν Y Z ↔ ∀ x : α, (ν.map Z) (Set.Ici x) ≤ (μ.map Y) (Set.Ici x) := by
  constructor
  · intro h x
    exact h.measure_map_Ici hY hZ (hIci x)
  · intro h x
    have hx := h x
    rwa [Measure.map_apply_of_aemeasurable hZ (hIci x),
      Measure.map_apply_of_aemeasurable hY (hIci x)] at hx

/-- Real-valued measure characterization of first-order stochastic domination for finite (in
particular, probability) measures. -/
theorem stochasticallyDominates_iff_measureReal {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (Y : Ω₁ → α) (Z : Ω₂ → α) :
    StochasticallyDominates μ ν Y Z ↔
      ∀ x : α, ν.real {ω | x ≤ Z ω} ≤ μ.real {ω | x ≤ Y ω} := by
  constructor
  · intro h x
    exact ENNReal.toReal_mono (measure_ne_top μ _) (h x)
  · intro h x
    exact (ENNReal.toReal_le_toReal (measure_ne_top ν _) (measure_ne_top μ _)).mp (h x)

/-- Real-valued upper-tail inequality extracted from `StochasticallyDominates` for finite
measures. -/
theorem StochasticallyDominates.measureReal_ge_le {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Y : Ω₁ → α} {Z : Ω₂ → α}
    (h : StochasticallyDominates μ ν Y Z) (x : α) :
    ν.real {ω | x ≤ Z ω} ≤ μ.real {ω | x ≤ Y ω} :=
  (stochasticallyDominates_iff_measureReal Y Z).mp h x

/-- Construct `StochasticallyDominates` from real-valued upper-tail inequalities on finite (in
particular, probability) measures. -/
theorem StochasticallyDominates.of_measure_ge_real {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Y : Ω₁ → α} {Z : Ω₂ → α}
    (h : ∀ x : α, ν.real {ω | x ≤ Z ω} ≤ μ.real {ω | x ≤ Y ω}) :
    StochasticallyDominates μ ν Y Z :=
  (stochasticallyDominates_iff_measureReal Y Z).mpr h

/-- Strict lower-tail reversal for probability measures on a linear order: if `Y` stochastically
dominates `Z`, then `μ {ω | Y ω < x} ≤ ν {ω | Z ω < x}` whenever both upper tails are measurable.
-/
theorem StochasticallyDominates.measure_lt_ge {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [LinearOrder α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Y : Ω₁ → α} {Z : Ω₂ → α}
    (h : StochasticallyDominates μ ν Y Z) {x : α}
    (hY : MeasurableSet {ω | x ≤ Y ω}) (hZ : MeasurableSet {ω | x ≤ Z ω}) :
    μ {ω | Y ω < x} ≤ ν {ω | Z ω < x} := by
  have hYc : {ω | Y ω < x} = {ω | x ≤ Y ω}ᶜ := by
    ext ω
    exact not_le.symm
  have hZc : {ω | Z ω < x} = {ω | x ≤ Z ω}ᶜ := by
    ext ω
    exact not_le.symm
  rw [hYc, hZc, prob_compl_eq_one_sub hY, prob_compl_eq_one_sub hZ]
  exact tsub_le_tsub_left (h x) 1

/-! ### Monotone transformations, Galois connections, shifts, and scalings -/

/-- Stability of first-order stochastic domination under the upper adjoint of a Galois connection.
-/
theorem StochasticallyDominates.comp_galoisConnection {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] [Preorder β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → α} {Z : Ω₂ → α} (h : StochasticallyDominates μ ν Y Z)
    {l : β → α} {f : α → β} (gc : GaloisConnection l f) :
    StochasticallyDominates μ ν (f ∘ Y) (f ∘ Z) := by
  intro b
  have hZ : {ω | b ≤ (f ∘ Z) ω} = {ω | l b ≤ Z ω} := by
    ext ω
    exact (gc b (Z ω)).symm
  have hY : {ω | b ≤ (f ∘ Y) ω} = {ω | l b ≤ Y ω} := by
    ext ω
    exact (gc b (Y ω)).symm
  rw [hZ, hY]
  exact h (l b)

/-- Stability of first-order stochastic domination under order isomorphisms. -/
theorem StochasticallyDominates.comp_orderIso {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Preorder α] [Preorder β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → α} {Z : Ω₂ → α} (h : StochasticallyDominates μ ν Y Z) (e : α ≃o β) :
    StochasticallyDominates μ ν (e ∘ Y) (e ∘ Z) :=
  h.comp_galoisConnection e.symm.to_galoisConnection

/-- Stability of first-order stochastic domination under any monotone map from a well-ordered
linear order (such as `ℕ` or `WithTop ℕ`) into an arbitrary preorder. -/
theorem StochasticallyDominates.comp_monotone_of_wellFoundedLT {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [LinearOrder α] [WellFoundedLT α] [Preorder β]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → α} {Z : Ω₂ → α}
    (h : StochasticallyDominates μ ν Y Z) {f : α → β} (hf : Monotone f) :
    StochasticallyDominates μ ν (f ∘ Y) (f ∘ Z) := by
  intro b
  by_cases hne : {a : α | b ≤ f a}.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := WellFounded.has_min wellFounded_lt {a : α | b ≤ f a} hne
    have hiff : ∀ a : α, b ≤ f a ↔ a₀ ≤ a := fun a ↦
      ⟨fun ha ↦ not_lt.mp (hmin a ha), fun ha ↦ ha₀.trans (hf ha)⟩
    have hZ : {ω | b ≤ (f ∘ Z) ω} = {ω | a₀ ≤ Z ω} := by
      ext ω
      exact hiff (Z ω)
    have hY : {ω | b ≤ (f ∘ Y) ω} = {ω | a₀ ≤ Y ω} := by
      ext ω
      exact hiff (Y ω)
    rw [hZ, hY]
    exact h a₀
  · have hemp : ∀ a : α, ¬ b ≤ f a := fun a ha ↦ hne ⟨a, ha⟩
    have hZ : {ω | b ≤ (f ∘ Z) ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω ↦ hemp (Z ω)
    have hY : {ω | b ≤ (f ∘ Y) ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω ↦ hemp (Y ω)
    rw [hZ, hY]
    simp

/-- Helper: every nonempty upward-closed set `U` in a second-countable linearly ordered topological
space with the order topology is either a single closed upper ray `Set.Ici m` or a countable
monotone union `⋃ n : ℕ, Set.Ici (a n)`. -/
private theorem exists_antitone_iUnion_Ici_of_upper {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α]
    {U : Set α} (hne : U.Nonempty) (hup : ∀ ⦃x y : α⦄, x ∈ U → x ≤ y → y ∈ U) :
    ∃ a : ℕ → α, Antitone a ∧ U = ⋃ n : ℕ, Set.Ici (a n) := by
  by_cases hmin : ∃ m ∈ U, ∀ x ∈ U, m ≤ x
  · obtain ⟨m, hmU, hm⟩ := hmin
    refine ⟨fun _ ↦ m, fun _ _ _ ↦ le_rfl, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ici, exists_const]
    exact ⟨fun hx ↦ hm x hx, fun hmx ↦ hup hmU hmx⟩
  · push Not at hmin
    have : Nonempty U := hne.to_subtype
    obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense U
    have hs_ne : s.Nonempty := by
      rcases Set.eq_empty_or_nonempty s with rfl | h
      · exact False.elim (hs_dense.nonempty.ne_empty rfl)
      · exact h
    obtain ⟨e, he⟩ := hs_count.exists_eq_range hs_ne
    let a : ℕ → α := fun n ↦
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ (e k).1)
    have ha_anti : Antitone a := by
      intro m n hmn
      exact Finset.inf'_mono (f := fun k ↦ (e k).1)
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one
    have ha_mem : ∀ n : ℕ, a n ∈ U := by
      intro n
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
        (s := Finset.range (n + 1)) Finset.nonempty_range_add_one (fun k ↦ (e k).1)
      change (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ (e k).1) ∈ U
      rw [hk]
      exact (e k).2
    refine ⟨a, ha_anti, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ici]
    constructor
    · intro hxU
      obtain ⟨y, hyU, hyx⟩ := hmin x hxU
      let V : Set U := Subtype.val ⁻¹' Set.Iio x
      have hV_open : IsOpen V := isOpen_Iio.preimage continuous_subtype_val
      have hV_ne : V.Nonempty := ⟨⟨y, hyU⟩, hyx⟩
      obtain ⟨z, hzV, hzs⟩ := hs_dense.inter_open_nonempty V hV_open hV_ne
      rw [he] at hzs
      obtain ⟨k, rfl⟩ := hzs
      refine ⟨k, ?_⟩
      have hle : a k ≤ (e k).1 :=
        Finset.inf'_le (fun j ↦ (e j).1) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hle.trans (le_of_lt hzV)
    · rintro ⟨n, hn⟩
      exact hup (ha_mem n) hn

/-- Stability of first-order stochastic domination under any monotone map `f : α → β` on a
second-countable linearly ordered space with the order topology (including `ℝ`, `ℤ`, `ℚ`, `ℕ`,
`ℝ≥0`, and `ℝ≥0∞`). -/
theorem StochasticallyDominates.comp_monotone {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] [Preorder β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → α} {Z : Ω₂ → α} (h : StochasticallyDominates μ ν Y Z)
    {f : α → β} (hf : Monotone f) :
    StochasticallyDominates μ ν (f ∘ Y) (f ∘ Z) := by
  intro b
  let U : Set α := {a : α | b ≤ f a}
  by_cases hne : U.Nonempty
  · have hup : ∀ ⦃x y : α⦄, x ∈ U → x ≤ y → y ∈ U := fun x y hx hxy ↦ hx.trans (hf hxy)
    obtain ⟨a, ha_anti, hU⟩ := exists_antitone_iUnion_Ici_of_upper hne hup
    have hZ : {ω | b ≤ (f ∘ Z) ω} = ⋃ n : ℕ, {ω | a n ≤ Z ω} := by
      ext ω
      change Z ω ∈ U ↔ _
      rw [hU]
      simp
    have hY : {ω | b ≤ (f ∘ Y) ω} = ⋃ n : ℕ, {ω | a n ≤ Y ω} := by
      ext ω
      change Y ω ∈ U ↔ _
      rw [hU]
      simp
    have hZ_mono : Monotone (fun n : ℕ ↦ {ω | a n ≤ Z ω}) := fun m n hmn ω hω ↦
      (ha_anti hmn).trans hω
    have hY_mono : Monotone (fun n : ℕ ↦ {ω | a n ≤ Y ω}) := fun m n hmn ω hω ↦
      (ha_anti hmn).trans hω
    rw [hZ, hY, hZ_mono.measure_iUnion, hY_mono.measure_iUnion]
    exact iSup_mono fun n ↦ h (a n)
  · have hemp : ∀ a : α, ¬ b ≤ f a := fun a ha ↦ hne ⟨a, ha⟩
    have hZ : {ω | b ≤ (f ∘ Z) ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω ↦ hemp (Z ω)
    have hY : {ω | b ≤ (f ∘ Y) ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω ↦ hemp (Y ω)
    rw [hZ, hY]
    simp

/-- Right translation invariance of first-order stochastic domination in any ordered additive
commutative group (such as `ℝ`, `ℤ`, or `ℚ`). -/
theorem StochasticallyDominates.add_const {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → α} {Z : Ω₂ → α}
    (h : StochasticallyDominates μ ν Y Z) (c : α) :
    StochasticallyDominates μ ν (fun ω ↦ Y ω + c) (fun ω ↦ Z ω + c) :=
  h.comp_galoisConnection (l := fun b ↦ b - c) (f := fun a ↦ a + c)
    (fun _ _ ↦ sub_le_iff_le_add)

/-- Right translation invariance of first-order stochastic domination for `ℕ`-valued random
variables. -/
theorem StochasticallyDominates.add_const_nat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → ℕ} {Z : Ω₂ → ℕ}
    (h : StochasticallyDominates μ ν Y Z) (c : ℕ) :
    StochasticallyDominates μ ν (fun ω ↦ Y ω + c) (fun ω ↦ Z ω + c) :=
  h.comp_monotone_of_wellFoundedLT (f := fun a : ℕ ↦ a + c)
    fun _ _ hab ↦ Nat.add_le_add_right hab c

/-- Right translation invariance of first-order stochastic domination for `WithTop ℕ`-valued random
variables. -/
theorem StochasticallyDominates.add_const_withTop_nat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → WithTop ℕ} {Z : Ω₂ → WithTop ℕ}
    (h : StochasticallyDominates μ ν Y Z) (c : WithTop ℕ) :
    StochasticallyDominates μ ν (fun ω ↦ Y ω + c) (fun ω ↦ Z ω + c) :=
  h.comp_monotone_of_wellFoundedLT (f := fun a : WithTop ℕ ↦ a + c)
    fun _ _ hab ↦ by dsimp only; gcongr

/-- Nonnegative scalar multiplication preserves first-order stochastic domination for `ℝ`-valued
random variables. -/
theorem StochasticallyDominates.mul_const {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → ℝ} {Z : Ω₂ → ℝ}
    (h : StochasticallyDominates μ ν Y Z) {c : ℝ} (hc : 0 ≤ c) :
    StochasticallyDominates μ ν (fun ω ↦ Y ω * c) (fun ω ↦ Z ω * c) :=
  h.comp_monotone (monotone_mul_right_of_nonneg hc)

/-- Multiplication by any constant `c : ℕ` preserves first-order stochastic domination for
`ℕ`-valued random variables. -/
theorem StochasticallyDominates.mul_const_nat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → ℕ} {Z : Ω₂ → ℕ}
    (h : StochasticallyDominates μ ν Y Z) (c : ℕ) :
    StochasticallyDominates μ ν (fun ω ↦ Y ω * c) (fun ω ↦ Z ω * c) :=
  h.comp_monotone_of_wellFoundedLT (f := fun a : ℕ ↦ a * c)
    fun _ _ hab ↦ Nat.mul_le_mul_right c hab

/-- Multiplication by any constant `c : WithTop ℕ` preserves first-order stochastic domination for
`WithTop ℕ`-valued random variables. -/
theorem StochasticallyDominates.mul_const_withTop_nat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → WithTop ℕ} {Z : Ω₂ → WithTop ℕ}
    (h : StochasticallyDominates μ ν Y Z) (c : WithTop ℕ) :
    StochasticallyDominates μ ν (fun ω ↦ Y ω * c) (fun ω ↦ Z ω * c) :=
  h.comp_monotone_of_wellFoundedLT (f := fun a : WithTop ℕ ↦ a * c)
    fun _ _ hab ↦ by dsimp only; gcongr

/-! ### Strict upper-tail domination and Lebesgue expectation comparison -/

/-- Helper equivalence between strict and successor non-strict integer thresholds in `WithTop ℕ`. -/
private theorem withTop_coe_lt_iff_succ_le (t : ℕ) (a : WithTop ℕ) :
    (t : WithTop ℕ) < a ↔ ((t + 1 : ℕ) : WithTop ℕ) ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    exact WithTop.coe_lt_coe.trans (Nat.succ_le_iff.symm.trans WithTop.coe_le_coe.symm)

/-- Strict upper-tail inequality for `WithTop ℕ`-valued random variables. -/
theorem StochasticallyDominates.measure_gt_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → WithTop ℕ} {Z : Ω₂ → WithTop ℕ}
    (h : StochasticallyDominates μ ν Y Z) (t : ℕ) :
    ν {ω | (t : WithTop ℕ) < Z ω} ≤ μ {ω | (t : WithTop ℕ) < Y ω} := by
  have hZ : {ω | (t : WithTop ℕ) < Z ω} = {ω | ((t + 1 : ℕ) : WithTop ℕ) ≤ Z ω} := by
    ext ω
    exact withTop_coe_lt_iff_succ_le t (Z ω)
  have hY : {ω | (t : WithTop ℕ) < Y ω} = {ω | ((t + 1 : ℕ) : WithTop ℕ) ≤ Y ω} := by
    ext ω
    exact withTop_coe_lt_iff_succ_le t (Y ω)
  rw [hZ, hY]
  exact h ((t + 1 : ℕ) : WithTop ℕ)

/-- Strict upper-tail inequality for `ℕ`-valued random variables. -/
theorem StochasticallyDominates.measure_gt_le_nat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → ℕ} {Z : Ω₂ → ℕ}
    (h : StochasticallyDominates μ ν Y Z) (t : ℕ) :
    ν {ω | t < Z ω} ≤ μ {ω | t < Y ω} := by
  have hZ : {ω | t < Z ω} = {ω | t + 1 ≤ Z ω} := by
    ext ω
    exact Nat.succ_le_iff.symm
  have hY : {ω | t < Y ω} = {ω | t + 1 ≤ Y ω} := by
    ext ω
    exact Nat.succ_le_iff.symm
  rw [hZ, hY]
  exact h (t + 1)

/-- Strict upper-tail inequality for `ℝ`-valued random variables. -/
theorem StochasticallyDominates.measure_gt_le_real {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → ℝ} {Z : Ω₂ → ℝ}
    (h : StochasticallyDominates μ ν Y Z) (x : ℝ) :
    ν {ω | x < Z ω} ≤ μ {ω | x < Y ω} := by
  have hZ : {ω | x < Z ω} = ⋃ n : ℕ, {ω | x + ((n : ℝ) + 1)⁻¹ ≤ Z ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨n, ?_⟩
      rw [one_div] at hn
      linarith
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hY : {ω | x < Y ω} = ⋃ n : ℕ, {ω | x + ((n : ℝ) + 1)⁻¹ ≤ Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨n, ?_⟩
      rw [one_div] at hn
      linarith
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hanti : Antitone (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹) := fun m n hmn ↦ by
    change x + ((n : ℝ) + 1)⁻¹ ≤ x + ((m : ℝ) + 1)⁻¹
    gcongr
  have hZ_mono : Monotone (fun n : ℕ ↦ {ω | x + ((n : ℝ) + 1)⁻¹ ≤ Z ω}) :=
    fun m n hmn ω hω ↦ (hanti hmn).trans hω
  have hY_mono : Monotone (fun n : ℕ ↦ {ω | x + ((n : ℝ) + 1)⁻¹ ≤ Y ω}) :=
    fun m n hmn ω hω ↦ (hanti hmn).trans hω
  rw [hZ, hY, hZ_mono.measure_iUnion, hY_mono.measure_iUnion]
  exact iSup_mono fun n ↦ h (x + ((n : ℝ) + 1)⁻¹)

/-- **Lebesgue expectation inequality for `WithTop ℕ`-valued random variables.** If `Y`
stochastically dominates `Z` and both are measurable, then the extended-real Lebesgue integral of
`ENat.toENNReal ∘ Z` under `ν` is at most that of `ENat.toENNReal ∘ Y` under `μ`. -/
theorem StochasticallyDominates.lintegral_toENNReal_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {Y : Ω₁ → WithTop ℕ} {Z : Ω₂ → WithTop ℕ}
    (h : StochasticallyDominates μ ν Y Z) (hY : Measurable Y) (hZ : Measurable Z) :
    ∫⁻ ω, ENat.toENNReal (Z ω) ∂ν ≤ ∫⁻ ω, ENat.toENNReal (Y ω) ∂μ := by
  rw [MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ ν hZ,
    MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ μ hY]
  exact tsum_le_tsum fun k ↦ h ((k + 1 : ℕ) : WithTop ℕ)

/-- **Lebesgue expectation inequality for `ℕ`-valued random variables.** If `Y` stochastically
dominates `Z` and both are measurable, then `∫⁻ ω, (Z ω : ℝ≥0∞) ∂ν ≤ ∫⁻ ω, (Y ω : ℝ≥0∞) ∂μ`. -/
theorem StochasticallyDominates.lintegral_coe_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} {Y : Ω₁ → ℕ} {Z : Ω₂ → ℕ}
    (h : StochasticallyDominates μ ν Y Z) (hY : Measurable Y) (hZ : Measurable Z) :
    ∫⁻ ω, (Z ω : ℝ≥0∞) ∂ν ≤ ∫⁻ ω, (Y ω : ℝ≥0∞) ∂μ := by
  have hcast : StochasticallyDominates μ ν
      (fun ω ↦ (Y ω : WithTop ℕ)) (fun ω ↦ (Z ω : WithTop ℕ)) :=
    h.comp_monotone_of_wellFoundedLT (f := fun n : ℕ ↦ (n : WithTop ℕ))
      fun _ _ hab ↦ WithTop.coe_le_coe.mpr hab
  have hcoe : Measurable (fun n : ℕ ↦ (n : WithTop ℕ)) := measurable_of_countable _
  have hle := hcast.lintegral_toENNReal_le (hcoe.comp hY) (hcoe.comp hZ)
  have hcoe_eq : ∀ n : ℕ, ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) := fun n ↦ by
    exact ENat.toENNReal_coe n
  simpa only [hcoe_eq] using hle

/-! ### Concrete non-degenerate witnesses -/

/-- **Dirac characterization.** On any preordered measurable space in which closed upper rays
`Set.Ici x` are measurable, the Dirac mass at `b` stochastically dominates the Dirac mass at `a`
if and only if `a ≤ b`. -/
theorem stochasticallyDominates_dirac_iff {α : Type*} [MeasurableSpace α] [Preorder α]
    (hIci : ∀ x : α, MeasurableSet (Set.Ici x)) (a b : α) :
    StochasticallyDominates (Measure.dirac b) (Measure.dirac a) id id ↔ a ≤ b := by
  constructor
  · intro h
    have ha := h a
    change (Measure.dirac a) (Set.Ici a) ≤ (Measure.dirac b) (Set.Ici a) at ha
    rw [Measure.dirac_apply' a (hIci a), Measure.dirac_apply' b (hIci a)] at ha
    by_contra hab
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hab] at ha
  · intro hab x
    change (Measure.dirac a) (Set.Ici x) ≤ (Measure.dirac b) (Set.Ici x)
    rw [Measure.dirac_apply' a (hIci x), Measure.dirac_apply' b (hIci x)]
    by_cases hxa : x ≤ a
    · have hxb : x ≤ b := hxa.trans hab
      simp [Set.indicator_of_mem, hxa, hxb]
    · simp [Set.indicator_of_notMem, hxa]

/-- **Non-degenerate two-point strict domination witness.** There exist non-Dirac probability
measures `μ` and `ν` on `Bool` and measurable random variables `Y, Z : Bool → WithTop ℕ` such that
`Y` under `μ` strictly stochastically dominates `Z` under `ν` (so the reverse domination fails) and
the expected value of `Z` under `ν` is strictly smaller than that of `Y` under `μ`. -/
theorem witness_stochasticallyDominates_twoPoint :
    ∃ (μ ν : Measure Bool) (Y Z : Bool → WithTop ℕ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ {false} = (1 / 4 : ℝ≥0∞) ∧ μ {true} = (3 / 4 : ℝ≥0∞) ∧
      ν {false} = (3 / 4 : ℝ≥0∞) ∧ ν {true} = (1 / 4 : ℝ≥0∞) ∧
      Measurable Y ∧ Measurable Z ∧
      StochasticallyDominates μ ν Y Z ∧
      ¬ StochasticallyDominates ν μ Z Y ∧
      ∫⁻ ω, ENat.toENNReal (Z ω) ∂ν < ∫⁻ ω, ENat.toENNReal (Y ω) ∂μ := by
  let μ : Measure Bool :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true
  let ν : Measure Bool :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
  let Y : Bool → WithTop ℕ := fun b ↦ if b then (1 : WithTop ℕ) else 0
  have h14 : (1 / 4 : ℝ≥0∞) + (3 / 4 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hμ_univ : μ Set.univ = 1 := by
    simpa [μ] using h14
  have hν_univ : ν Set.univ = 1 := by
    simpa [ν, add_comm] using h14
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hμ_false : μ {false} = (1 / 4 : ℝ≥0∞) := by simp [μ]
  have hμ_true : μ {true} = (3 / 4 : ℝ≥0∞) := by simp [μ]
  have hν_false : ν {false} = (3 / 4 : ℝ≥0∞) := by simp [ν]
  have hν_true : ν {true} = (1 / 4 : ℝ≥0∞) := by simp [ν]
  have hY_meas : Measurable Y := measurable_of_countable Y
  have hset0 : {ω : Bool | (0 : WithTop ℕ) ≤ Y ω} = Set.univ := by
    ext b
    cases b <;> simp [Y]
  have hset1 : {ω : Bool | (1 : WithTop ℕ) ≤ Y ω} = {true} := by
    ext b
    cases b <;> simp [Y]
  have hlt13 : (1 / 4 : ℝ≥0∞) < (3 / 4 : ℝ≥0∞) :=
    ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
  have hdom : StochasticallyDominates μ ν Y Y := by
    intro x
    induction x using WithTop.recTopCoe with
    | top =>
      have hemp : {ω : Bool | (⊤ : WithTop ℕ) ≤ Y ω} = ∅ := by
        ext b
        cases b <;> simp [Y]
      rw [hemp]
      simp
    | coe n =>
      match n with
      | 0 =>
        change ν {ω : Bool | (0 : WithTop ℕ) ≤ Y ω} ≤ μ {ω : Bool | (0 : WithTop ℕ) ≤ Y ω}
        rw [hset0, hμ_univ, hν_univ]
      | 1 =>
        change ν {ω : Bool | (1 : WithTop ℕ) ≤ Y ω} ≤ μ {ω : Bool | (1 : WithTop ℕ) ≤ Y ω}
        rw [hset1, hν_true, hμ_true]
        exact le_of_lt hlt13
      | n + 2 =>
        have hemp : {ω : Bool | (WithTop.some (n + 2) : WithTop ℕ) ≤ Y ω} = ∅ := by
          ext b
          cases b with
          | false => simp [Y]
          | true =>
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Y, ↓reduceIte]
            change ¬ (WithTop.some (n + 2) : WithTop ℕ) ≤ WithTop.some 1
            rw [WithTop.coe_le_coe]
            omega
        change ν {ω : Bool | (WithTop.some (n + 2) : WithTop ℕ) ≤ Y ω} ≤
          μ {ω : Bool | (WithTop.some (n + 2) : WithTop ℕ) ≤ Y ω}
        rw [hemp]
        simp
  have hnot : ¬ StochasticallyDominates ν μ Y Y := by
    intro hrev
    have h1 := hrev 1
    rw [hset1, hμ_true, hν_true] at h1
    exact not_lt_of_ge h1 hlt13
  have h0e : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  have h1e : ENat.toENNReal (1 : WithTop ℕ) = 1 := ENat.toENNReal_one
  have hint_lt : ∫⁻ ω, ENat.toENNReal (Y ω) ∂ν < ∫⁻ ω, ENat.toENNReal (Y ω) ∂μ := by
    have hZint : ∫⁻ ω, ENat.toENNReal (Y ω) ∂ν = (1 / 4 : ℝ≥0∞) := by
      simp [ν, Y, lintegral_add_measure, lintegral_smul_measure, h0e, h1e]
    have hYint : ∫⁻ ω, ENat.toENNReal (Y ω) ∂μ = (3 / 4 : ℝ≥0∞) := by
      simp [μ, Y, lintegral_add_measure, lintegral_smul_measure, h0e, h1e]
    rw [hZint, hYint]
    exact hlt13
  exact ⟨μ, ν, Y, Y, hμ_prob, hν_prob, hμ_false, hμ_true, hν_false, hν_true,
    hY_meas, hY_meas, hdom, hnot, hint_lt⟩

end ProbabilityTheory

