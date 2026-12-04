/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovianEvolvingGraph.FloodingExpansion
public import TauCeti.Combinatorics.SimpleGraph.Measurable
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Markovian Evolving Graphs and High-Probability Flooding Bounds

This module couples homogeneous stationary Markov chains `(ν, κ)` (observed via a measurable graph
projection `f : α → SimpleGraph V`, including `id` when `α = SimpleGraph V`) with multi-scale
vertex-expansion bounds on synchronous flooding completion time:

1. **Path-space measurability of flooding observables**: on a finite vertex set `V`, cylinder
   factorization through `Fin T → SimpleGraph V` yields measurability of
   `SimpleGraph.sourceFloodingTime` and `SimpleGraph.floodingTime` along any measurable projection
   `f : α → SimpleGraph V`.
2. **Stationary finite-horizon intersection bounds**: if `κ.Invariant ν` holds for a probability
   measure `ν`, then every time-`t` marginal of `markovChainLaw ν κ` equals `ν`, and any measurable
   state event `A` holds over all steps `t < m` with probability at least `1 - m * (1 - ν.real A)`.
3. **High-probability flooding upper bounds on stationary Markovian evolving graphs**: combining
   the `(Fintype.card V - 1)`-horizon deterministic expansion theorems with stationary marginals
   yields explicit `(2 * ⌊Σ⌋₊ + 4)`, pure multiplicative `14 * Σ` (`3 ≤ Fintype.card V`), and
   harmonic `22 * H` (`2 ≤ Fintype.card V`) high-probability bounds on `floodingTime` with zero
   independence assumptions across time steps.

## Main declarations

* `SimpleGraph.IsExpanderWithProb`: probabilistic `(h, k)`-node expansion predicate on
  `Measure (SimpleGraph V)`.
* `SimpleGraph.measurable_sourceFloodingTime_comp`, `SimpleGraph.measurable_floodingTime_comp`,
  `SimpleGraph.measurableSet_isNodeExpander`.
* `TauCeti.Probability.markovChainLaw_map_proj_eval_of_invariant`,
  `TauCeti.Probability.markovChainLaw_real_forall_lt_mem_ge`,
  `TauCeti.Probability.measureReal_inter_ge_one_sub_add`,
  `TauCeti.Probability.eq_of_invariant_of_isIrreducible_of_isAperiodic`.
* `SimpleGraph.markovChainLaw_real_floodingTime_le_floor_ge`,
  `SimpleGraph.exists_markovChainLaw_real_floodingTime_le_mul_expansionTimeSum`,
  `SimpleGraph.exists_markovChainLaw_real_floodingTime_le_mul_harmonicExpansionSum`.
* `SimpleGraph.markovChainLaw_real_floodingTime_top_eq_one`,
  `SimpleGraph.markovChainLaw_real_floodingTime_bot_eq_top`: concrete `[Nontrivial]` stationary
  Markovian evolving graph witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal

namespace TauCeti.Probability

section StationaryUnionBounds

variable {α : Type*} [MeasurableSpace α]

/-- Two-event probability intersection lower bound: if `P.real E₁ ≥ 1 - p₁` and
`P.real E₂ ≥ 1 - p₂` on a probability space, then `P.real (E₁ ∩ E₂) ≥ 1 - p₁ - p₂`. -/
theorem measureReal_inter_ge_one_sub_add {P : Measure α} [IsProbabilityMeasure P]
    {E₁ E₂ : Set α} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {p₁ p₂ : ℝ} (h₁ : 1 - p₁ ≤ P.real E₁) (h₂ : 1 - p₂ ≤ P.real E₂) :
    1 - p₁ - p₂ ≤ P.real (E₁ ∩ E₂) := by
  have hcompl : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
  have hmeas : MeasurableSet (E₁ ∩ E₂) := hE₁.inter hE₂
  have h1c : P.real E₁ᶜ ≤ p₁ := by
    rw [measureReal_compl hE₁, probReal_univ]
    linarith
  have h2c : P.real E₂ᶜ ≤ p₂ := by
    rw [measureReal_compl hE₂, probReal_univ]
    linarith
  have hunion : P.real (E₁ᶜ ∪ E₂ᶜ) ≤ P.real E₁ᶜ + P.real E₂ᶜ :=
    measureReal_union_le E₁ᶜ E₂ᶜ
  have hEq : P.real (E₁ ∩ E₂) = 1 - P.real (E₁ ∩ E₂)ᶜ := by
    have := measureReal_add_measureReal_compl (μ := P) hmeas
    rw [probReal_univ] at this
    linarith
  rw [hEq, hcompl]
  linarith

/-- Under `κ.Invariant ν`, the time-`t` marginal of `markovChainLaw ν κ` pushed forward along a
measurable observable `f : α → β` equals `ν.map f`. -/
theorem markovChainLaw_map_proj_eval_of_invariant {β : Type*} [MeasurableSpace β]
    {ν : Measure α} {κ : Kernel α α} [IsMarkovKernel κ] (hν : κ.Invariant ν)
    {f : α → β} (hf : Measurable f) (t : ℕ) :
    (markovChainLaw ν κ).map (fun ω ↦ f (ω t)) = ν.map f := by
  change (markovChainLaw ν κ).map (f ∘ fun ω ↦ ω t) = ν.map f
  rw [← Measure.map_map hf (measurable_pi_apply t), Measure.markovChainLaw_map_eval, hν.pow_comp]

/-- Finite-horizon stationary union bound: if `κ.Invariant ν` for a probability measure `ν` and
`A : Set α` is measurable, then `(markovChainLaw ν κ).real {ω | ∀ t < m, ω t ∈ A}` is at least
`1 - m * (1 - ν.real A)`. -/
theorem markovChainLaw_real_forall_lt_mem_ge
    {ν : Measure α} [IsProbabilityMeasure ν] {κ : Kernel α α} [IsMarkovKernel κ]
    (hν : κ.Invariant ν) {A : Set α} (hA : MeasurableSet A) (m : ℕ) :
    1 - (m : ℝ) * (1 - ν.real A) ≤
      (markovChainLaw ν κ).real {ω : ℕ → α | ∀ t < m, ω t ∈ A} := by
  let P := markovChainLaw ν κ
  let bad : ℕ → Set (ℕ → α) := fun t ↦ (fun ω : ℕ → α ↦ ω t) ⁻¹' Aᶜ
  have hbad_meas : ∀ t, MeasurableSet (bad t) :=
    fun t ↦ (measurable_pi_apply t) hA.compl
  have hbad_prob : ∀ t, P.real (bad t) = 1 - ν.real A := by
    intro t
    have hmap : P (bad t) = ν Aᶜ := by
      rw [← Measure.map_apply (measurable_pi_apply t) hA.compl,
        Measure.markovChainLaw_map_eval, hν.pow_comp]
    have hreal : P.real (bad t) = ν.real Aᶜ := by
      simp only [Measure.real, hmap]
    rw [hreal, measureReal_compl hA, probReal_univ]
  have heq : {ω : ℕ → α | ∀ t < m, ω t ∈ A} = (⋃ t ∈ Finset.range m, bad t)ᶜ := by
    ext ω
    simp [bad]
  have hunion_meas : MeasurableSet (⋃ t ∈ Finset.range m, bad t) :=
    Finset.measurableSet_biUnion _ fun t _ ↦ hbad_meas t
  have hunion_le : P.real (⋃ t ∈ Finset.range m, bad t) ≤ (m : ℝ) * (1 - ν.real A) := by
    calc P.real (⋃ t ∈ Finset.range m, bad t)
        ≤ ∑ t ∈ Finset.range m, P.real (bad t) :=
          measureReal_biUnion_finset_le (Finset.range m) bad
      _ = ∑ _t ∈ Finset.range m, (1 - ν.real A) := Finset.sum_congr rfl fun t _ ↦ hbad_prob t
      _ = (m : ℝ) * (1 - ν.real A) := by simp; ring
  rw [heq, measureReal_compl hunion_meas, probReal_univ]
  linarith


/-- **Uniqueness of stationary probability measures for irreducible aperiodic chains**: if `κ` is an
irreducible, aperiodic Markov kernel on a countable measurable-singleton state space `α`, then any
two invariant probability measures `μ` and `π` of `κ` coincide (`μ = π`), and every initial
probability law converges to `π` in total variation. -/
theorem eq_of_invariant_of_isIrreducible_of_isAperiodic [Countable α] [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    (hκ : κ.IsAperiodic) {μ π : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hμ : κ.Invariant μ) (hπ : κ.Invariant π) :
    μ = π := by
  have hlim := hπ.tendsto_tvDist_pow_comp hκ μ
  simp only [hμ.pow_comp] at hlim
  have htv : tvDist μ π = 0 := tendsto_const_nhds_iff.mp hlim
  refine Measure.ext_of_measureReal_singleton fun x ↦ ?_
  have habs := abs_measureReal_sub_le_tvDist (μ := μ) (ν := π) (measurableSet_singleton x)
  rw [htv, abs_nonpos_iff, sub_eq_zero] at habs
  exact habs

end StationaryUnionBounds

end TauCeti.Probability

namespace SimpleGraph

section MeasurabilityAndStationaryFlooding

variable {V : Type*} [Fintype V]

/-- A random graph measure `μ : Measure (SimpleGraph V)` is an **`(h, k)`-expander with probability
at least `p`** if `p ≤ μ.real {G | G.IsNodeExpander h k}`. -/
def IsExpanderWithProb (μ : Measure (SimpleGraph V)) (h k p : ℝ) : Prop :=
  p ≤ μ.real {G : SimpleGraph V | G.IsNodeExpander h k}

/-- Definitional unfolding of `SimpleGraph.IsExpanderWithProb`. -/
theorem isExpanderWithProb_def (μ : Measure (SimpleGraph V)) (h k p : ℝ) :
    IsExpanderWithProb μ h k p = (p ≤ μ.real {G : SimpleGraph V | G.IsNodeExpander h k}) := rfl

/-- Measurability of the `(h, k)`-node expander event on `SimpleGraph V`. -/
theorem measurableSet_isNodeExpander (h k : ℝ) :
    MeasurableSet {G : SimpleGraph V | G.IsNodeExpander h k} :=
  (Set.toFinite _).measurableSet

private lemma measurableSet_sourceFloodingTime_le_coe {α : Type*} [MeasurableSpace α]
    {f : α → SimpleGraph V} (hf : Measurable f) (s : V) (T : ℕ) :
    MeasurableSet {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ (T : ℕ∞)} := by
  let pref : (ℕ → α) → (Fin T → SimpleGraph V) := fun ω i ↦ f (ω i.1)
  have hpref : Measurable pref :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i.1)
  let extSeq : (Fin T → SimpleGraph V) → (ℕ → SimpleGraph V) :=
    fun g t ↦ if h : t < T then g ⟨t, h⟩ else ⊥
  let good : Set (Fin T → SimpleGraph V) :=
    {g | floodingInformed (extSeq g) s T = Finset.univ}
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have heq : {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ (T : ℕ∞)} =
      pref ⁻¹' good := by
    ext ω
    simp only [Set.mem_ofPred_eq, sourceFloodingTime_le_coe_iff, Set.mem_preimage, good]
    have hcongr : floodingInformed (fun t ↦ f (ω t)) s T =
        floodingInformed (extSeq (pref ω)) s T :=
      floodingInformed_congr s fun t ht ↦ by simp [extSeq, pref, ht]
    rw [hcongr]
  rw [heq]
  exact hpref hgood

/-- Along any measurable graph projection `f : α → SimpleGraph V`, `sourceFloodingTime` from `s` is
a measurable `ℕ∞`-valued path observable. -/
theorem measurable_sourceFloodingTime_comp {α : Type*} [MeasurableSpace α]
    {f : α → SimpleGraph V} (hf : Measurable f) (s : V) :
    Measurable (fun ω : ℕ → α ↦ sourceFloodingTime (fun t ↦ f (ω t)) s) := by
  refine measurable_to_countable' fun y ↦ ?_
  cases y with
  | top =>
    have heq : (fun ω : ℕ → α ↦ sourceFloodingTime (fun t ↦ f (ω t)) s) ⁻¹' {⊤} =
        ⋂ T : ℕ, {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ (T : ℕ∞)}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_le]
      constructor
      · intro htop T; rw [htop]; exact ENat.natCast_lt_top T
      · intro hall
        by_contra hne
        lift (sourceFloodingTime (fun t ↦ f (ω t)) s) to ℕ using hne with m hm
        exact (lt_irrefl (m : ℕ∞)) (hm ▸ hall m)
    rw [heq]
    exact MeasurableSet.iInter fun T ↦ (measurableSet_sourceFloodingTime_le_coe hf s T).compl
  | coe n =>
    cases n with
    | zero =>
      have heq : (fun ω : ℕ → α ↦ sourceFloodingTime (fun t ↦ f (ω t)) s) ⁻¹' {((0 : ℕ) : ℕ∞)} =
          {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ ((0 : ℕ) : ℕ∞)} := by
        ext ω; simp [nonpos_iff_eq_zero]
      rw [heq]
      exact measurableSet_sourceFloodingTime_le_coe hf s 0
    | succ n =>
      have heq :
          (fun ω : ℕ → α ↦ sourceFloodingTime (fun t ↦ f (ω t)) s) ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
            {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ ((n + 1 : ℕ) : ℕ∞)} \
              {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ (n : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
          not_le]
        constructor
        · intro h; rw [h]; exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self n)⟩
        · rintro ⟨hle, hgt⟩
          cases hval : sourceFloodingTime (fun t ↦ f (ω t)) s with
          | top => rw [hval] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top _))
          | coe m => rw [hval] at hle hgt; norm_cast at hle hgt ⊢; omega
      rw [heq]
      exact (measurableSet_sourceFloodingTime_le_coe hf s (n + 1)).diff
        (measurableSet_sourceFloodingTime_le_coe hf s n)

/-- Along any measurable graph projection `f : α → SimpleGraph V`, `floodingTime` is a measurable
`ℕ∞`-valued path observable. -/
theorem measurable_floodingTime_comp {α : Type*} [MeasurableSpace α]
    {f : α → SimpleGraph V} (hf : Measurable f) :
    Measurable (fun ω : ℕ → α ↦ floodingTime (fun t ↦ f (ω t))) := by
  by_cases hne : Nonempty V
  · have hle_meas : ∀ T : ℕ,
        MeasurableSet {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (T : ℕ∞)} := by
      intro T
      have heq : {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (T : ℕ∞)} =
          ⋂ s : V, {ω : ℕ → α | sourceFloodingTime (fun t ↦ f (ω t)) s ≤ (T : ℕ∞)} := by
        ext ω; simp [floodingTime_le_coe_iff]
      rw [heq]
      exact MeasurableSet.iInter fun s ↦ measurableSet_sourceFloodingTime_le_coe hf s T
    refine measurable_to_countable' fun y ↦ ?_
    cases y with
    | top =>
      have heq : (fun ω : ℕ → α ↦ floodingTime (fun t ↦ f (ω t))) ⁻¹' {⊤} =
          ⋂ T : ℕ, {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (T : ℕ∞)}ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_le]
        constructor
        · intro htop T; rw [htop]; exact ENat.natCast_lt_top T
        · intro hall
          by_contra hntop
          lift (floodingTime (fun t ↦ f (ω t))) to ℕ using hntop with m hm
          exact (lt_irrefl (m : ℕ∞)) (hm ▸ hall m)
      rw [heq]
      exact MeasurableSet.iInter fun T ↦ (hle_meas T).compl
    | coe n =>
      cases n with
      | zero =>
        have heq : (fun ω : ℕ → α ↦ floodingTime (fun t ↦ f (ω t))) ⁻¹' {((0 : ℕ) : ℕ∞)} =
            {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ ((0 : ℕ) : ℕ∞)} := by
          ext ω; simp [nonpos_iff_eq_zero]
        rw [heq]; exact hle_meas 0
      | succ n =>
        have heq :
            (fun ω : ℕ → α ↦ floodingTime (fun t ↦ f (ω t))) ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
              {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ ((n + 1 : ℕ) : ℕ∞)} \
                {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (n : ℕ∞)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
            not_le]
          constructor
          · intro h; rw [h]; exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self n)⟩
          · rintro ⟨hle, hgt⟩
            cases hval : floodingTime (fun t ↦ f (ω t)) with
            | top => rw [hval] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top _))
            | coe m => rw [hval] at hle hgt; norm_cast at hle hgt ⊢; omega
        rw [heq]; exact (hle_meas (n + 1)).diff (hle_meas n)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hconst : (fun ω : ℕ → α ↦ floodingTime (fun t ↦ f (ω t))) = fun _ ↦ 0 := by
      funext ω; exact floodingTime_of_subsingleton _
    rw [hconst]
    exact measurable_const

/-- Measurability of `{ω | floodingTime (f ∘ ω) ≤ B}`. -/
theorem measurableSet_floodingTime_comp_le {α : Type*} [MeasurableSpace α]
    {f : α → SimpleGraph V} (hf : Measurable f) (B : ℕ∞) :
    MeasurableSet {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ B} :=
  @measurable_floodingTime_comp V _ α _ f hf (Set.Iic B) trivial

/-- Measurability of `{ω | B < floodingTime (f ∘ ω)}`. -/
theorem measurableSet_lt_floodingTime_comp {α : Type*} [MeasurableSpace α]
    {f : α → SimpleGraph V} (hf : Measurable f) (B : ℕ∞) :
    MeasurableSet {ω : ℕ → α | B < floodingTime (fun t ↦ f (ω t))} :=
  @measurable_floodingTime_comp V _ α _ f hf (Set.Ioi B) trivial

/-- **Stationary Markovian Evolving Graph Explicit Flooding Bound**: if `κ.Invariant ν` holds on a
probability space `α`, `f : α → SimpleGraph V` is measurable, and the stationary snapshot `ν.map f`
is simultaneously an `(h i, k i)`-node expander for `1 ≤ i ≤ s` with probability at least `1 - q`,
then `floodingTime` is at most `2 * ⌊expansionTimeSum h k s⌋₊ + 4` with probability at least
`1 - (|V| - 1) * q`. -/
theorem markovChainLaw_real_floodingTime_le_floor_ge [Nonempty V]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {κ : Kernel α α} [IsMarkovKernel κ] (hν : κ.Invariant ν)
    {f : α → SimpleGraph V} (hf : Measurable f)
    {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s) (hh0 : h 0 = 1)
    (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hhs : h s = (Fintype.card V : ℝ) / 2)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    {q : ℝ}
    (hprob : 1 - q ≤
      (ν.map f).real {G : SimpleGraph V | ∀ i ∈ Finset.Icc 1 s, G.IsNodeExpander (h i) (k i)}) :
    1 - ((Fintype.card V - 1 : ℕ) : ℝ) * q ≤
      (markovChainLaw ν κ).real
        {ω : ℕ → α |
          floodingTime (fun t ↦ f (ω t)) ≤
            ((2 * Nat.floor (expansionTimeSum h k s) + 4 : ℕ) : ℕ∞)} := by
  let E : Set (SimpleGraph V) :=
    {G : SimpleGraph V | ∀ i ∈ Finset.Icc 1 s, G.IsNodeExpander (h i) (k i)}
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hA_meas : MeasurableSet (f ⁻¹' E) := hf hE_meas
  have hνA : 1 - q ≤ ν.real (f ⁻¹' E) := by
    have hmap : (ν.map f).real E = ν.real (f ⁻¹' E) := by
      simp only [Measure.real, Measure.map_apply hf hE_meas]
    linarith
  have hstep := markovChainLaw_real_forall_lt_mem_ge hν hA_meas (Fintype.card V - 1)
  have hsub : {ω : ℕ → α | ∀ t < Fintype.card V - 1, ω t ∈ f ⁻¹' E} ⊆
      {ω : ℕ → α |
        floodingTime (fun t ↦ f (ω t)) ≤
          ((2 * Nat.floor (expansionTimeSum h k s) + 4 : ℕ) : ℕ∞)} := by
    intro ω hω
    exact floodingTime_le_two_mul_floor_expansionTimeSum_add_four hs1 hh0 hmono hhs hk_pos hk_anti
      fun t ht i hi ↦ hω t ht i hi
  have hmono_prob := measureReal_mono (μ := markovChainLaw ν κ) hsub
  have hmul : ((Fintype.card V - 1 : ℕ) : ℝ) * (1 - ν.real (f ⁻¹' E)) ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * q :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- **Pure Multiplicative Stationary Markovian Flooding Bound (`3 ≤ |V|`)**: if `3 ≤ |V|` and the
stationary snapshot `ν.map f` is simultaneously an `(h i, k i)`-expander for `1 ≤ i ≤ s` with
probability at least `1 - 1 / |V| ^ 2`, then there exists `B ≤ 14 * expansionTimeSum h k s` such
that `floodingTime ≤ B` with probability at least `1 - ((|V| - 1) : ℝ) / |V| ^ 2` (and hence at
least `1 - 1 / |V|`). -/
theorem exists_markovChainLaw_real_floodingTime_le_mul_expansionTimeSum
    (hcard : 3 ≤ Fintype.card V)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {κ : Kernel α α} [IsMarkovKernel κ] (hν : κ.Invariant ν)
    {f : α → SimpleGraph V} (hf : Measurable f)
    {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s) (hh0 : h 0 = 1)
    (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hhs : h s = (Fintype.card V : ℝ) / 2)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    (hprob : 1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (ν.map f).real {G : SimpleGraph V | ∀ i ∈ Finset.Icc 1 s, G.IsNodeExpander (h i) (k i)}) :
    ∃ B : ℕ, (B : ℝ) ≤ 14 * expansionTimeSum h k s ∧
      1 - ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
        (markovChainLaw ν κ).real
          {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (B : ℕ∞)} ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw ν κ).real
          {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (B : ℕ∞)} := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let E : Set (SimpleGraph V) :=
    {G : SimpleGraph V | ∀ i ∈ Finset.Icc 1 s, G.IsNodeExpander (h i) (k i)}
  have hE_pos : 0 < (ν.map f).real E := by
    have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hsq : (9 : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℕ) := by nlinarith
    have hlt : 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤ 1 / 9 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
    linarith
  have hE_nonempty : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hE_pos
    linarith
  obtain ⟨G₀, hG₀⟩ := hE_nonempty
  have h1_mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩
  have hlb := one_third_le_expansionTimeSum_of_three_le_card hcard hs1 hh0 hmono hhs hk_pos
    hk_anti (hG₀ 1 h1_mem)
  let K := Nat.floor (expansionTimeSum h k s)
  have hK_le : (K : ℝ) ≤ expansionTimeSum h k s := Nat.floor_le (by linarith)
  have hmain := markovChainLaw_real_floodingTime_le_floor_ge hν hf hs1 hh0 hmono hhs hk_pos
    hk_anti hprob
  refine ⟨2 * K + 4, by push_cast; linarith, ?_, ?_⟩
  · simpa [K, div_eq_mul_inv] using hmain
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      by exact_mod_cast (show 0 < Fintype.card V by omega)
    have hfrac : ((Fintype.card V - 1 : ℕ) : ℝ) * (1 / (Fintype.card V : ℝ) ^ (2 : ℕ)) ≤
        1 / (Fintype.card V : ℝ) := by
      have hsub_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
        by exact_mod_cast Nat.sub_le (Fintype.card V) 1
      calc ((Fintype.card V - 1 : ℕ) : ℝ) * (1 / (Fintype.card V : ℝ) ^ (2 : ℕ))
          ≤ (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hsub_le (by positivity)
        _ = 1 / (Fintype.card V : ℝ) := by field_simp
    linarith

/-- **Harmonic Stationary Markovian Flooding Bound (`2 ≤ |V|`)**: if `2 ≤ |V|` and the stationary
snapshot `ν.map f` is simultaneously an `(i, k i)`-expander for `1 ≤ i ≤ |V| / 2` with probability
at least `1 - q` (`q < 1`), then there exists `B ≤ 22 * harmonicExpansionSum k (|V| / 2)` such that
`floodingTime ≤ B` with probability at least `1 - (|V| - 1) * q`. -/
theorem exists_markovChainLaw_real_floodingTime_le_mul_harmonicExpansionSum
    (hcard : 2 ≤ Fintype.card V)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {κ : Kernel α α} [IsMarkovKernel κ] (hν : κ.Invariant ν)
    {f : α → SimpleGraph V} (hf : Measurable f)
    {k : ℕ → ℝ}
    (hk_pos : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2),
      ∀ j ∈ Finset.Icc i (Fintype.card V / 2), k j ≤ k i)
    {q : ℝ} (hq : q < 1)
    (hprob : 1 - q ≤
      (ν.map f).real
        {G : SimpleGraph V |
          ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), G.IsNodeExpander (i : ℝ) (k i)}) :
    ∃ B : ℕ, (B : ℝ) ≤ 22 * harmonicExpansionSum k (Fintype.card V / 2) ∧
      1 - ((Fintype.card V - 1 : ℕ) : ℝ) * q ≤
        (markovChainLaw ν κ).real
          {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (B : ℕ∞)} := by
  let E : Set (SimpleGraph V) :=
    {G : SimpleGraph V |
      ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), G.IsNodeExpander (i : ℝ) (k i)}
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hE_nonempty : E.Nonempty := by
    by_contra hempty
    have hzero : (ν.map f).real E = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty]
    linarith
  obtain ⟨G₀, hG₀⟩ := hE_nonempty
  let H := harmonicExpansionSum k (Fintype.card V / 2)
  have hlb : (1 : ℝ) / 4 ≤ H :=
    one_fourth_le_harmonicExpansionSum (G₀ := G₀) hcard hk_pos hk_anti hG₀
  let B : ℕ := 2 * Nat.floor (3 * H) + 4
  have hfl : (Nat.floor (3 * H) : ℝ) ≤ 3 * H := Nat.floor_le (by linarith)
  refine ⟨B, by push_cast [B]; linarith, ?_⟩
  have hA_meas : MeasurableSet (f ⁻¹' E) := hf hE_meas
  have hνA : 1 - q ≤ ν.real (f ⁻¹' E) := by
    have hmap : (ν.map f).real E = ν.real (f ⁻¹' E) := by
      simp only [Measure.real, Measure.map_apply hf hE_meas]
    linarith
  have hstep := markovChainLaw_real_forall_lt_mem_ge hν hA_meas (Fintype.card V - 1)
  have hsub : {ω : ℕ → α | ∀ t < Fintype.card V - 1, ω t ∈ f ⁻¹' E} ⊆
      {ω : ℕ → α | floodingTime (fun t ↦ f (ω t)) ≤ (B : ℕ∞)} := by
    intro ω hω
    exact floodingTime_le_two_mul_floor_three_mul_harmonicExpansionSum_add_four hcard hk_pos
      hk_anti fun t ht i hi ↦ hω t ht i hi
  have hmono_prob := measureReal_mono (μ := markovChainLaw ν κ) hsub
  have hmul : ((Fintype.card V - 1 : ℕ) : ℝ) * (1 - ν.real (f ⁻¹' E)) ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * q :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- Concrete positive stationary witness: on any nontrivial finite vertex type `V`, the stationary
constant-complete Markov chain `(Measure.dirac ⊤, Kernel.id)` achieves `floodingTime = 1` with
probability `1`. -/
theorem markovChainLaw_real_floodingTime_top_eq_one [Nontrivial V] :
    (markovChainLaw (Measure.dirac (⊤ : SimpleGraph V)) Kernel.id).real
      {ω : ℕ → SimpleGraph V | floodingTime ω = 1} = 1 := by
  let P := markovChainLaw (Measure.dirac (⊤ : SimpleGraph V)) Kernel.id
  have hinv : (Kernel.id : Kernel (SimpleGraph V) (SimpleGraph V)).Invariant
      (Measure.dirac (⊤ : SimpleGraph V)) := by
    simp [Kernel.Invariant]
  have hall := markovChainLaw_real_forall_lt_mem_ge hinv
    (measurableSet_singleton (⊤ : SimpleGraph V)) 1
  have hdirac : (Measure.dirac (⊤ : SimpleGraph V)).real {(⊤ : SimpleGraph V)} = 1 := by
    simp [Measure.real]
  rw [hdirac] at hall
  have hsub : {ω : ℕ → SimpleGraph V | ∀ t < 1, ω t ∈ ({(⊤ : SimpleGraph V)} : Set _)} ⊆
      {ω : ℕ → SimpleGraph V | floodingTime ω = 1} := by
    intro ω hω
    have h0 : ω 0 = ⊤ := hω 0 Nat.zero_lt_one
    refine le_antisymm ?_ (one_le_floodingTime_of_nontrivial ω)
    change floodingTime ω ≤ ((1 : ℕ) : ℕ∞)
    rw [floodingTime_le_coe_congr (G₂ := fun _ ↦ ⊤)
      (fun t ht ↦ (show t = 0 by omega) ▸ h0)]
    exact (floodingTime_top_of_nontrivial (V := V)).le
  have hle1 : P.real {ω : ℕ → SimpleGraph V | floodingTime ω = 1} ≤ 1 := measureReal_le_one
  have hge1 : 1 ≤ P.real {ω : ℕ → SimpleGraph V | floodingTime ω = 1} := by
    have := measureReal_mono (μ := P) hsub
    linarith
  linarith

/-- Concrete negative/divergent stationary witness: on any nontrivial finite vertex type `V`, the
stationary constant-edgeless Markov chain `(Measure.dirac ⊥, Kernel.id)` has `floodingTime = ⊤`
with probability `1`. -/
theorem markovChainLaw_real_floodingTime_bot_eq_top [Nontrivial V] :
    (markovChainLaw (Measure.dirac (⊥ : SimpleGraph V)) Kernel.id).real
      {ω : ℕ → SimpleGraph V | floodingTime ω = ⊤} = 1 := by
  let P := markovChainLaw (Measure.dirac (⊥ : SimpleGraph V)) Kernel.id
  have hinv : (Kernel.id : Kernel (SimpleGraph V) (SimpleGraph V)).Invariant
      (Measure.dirac (⊥ : SimpleGraph V)) := by
    simp [Kernel.Invariant]
  have hall : ∀ T : ℕ,
      1 ≤ P.real {ω : ℕ → SimpleGraph V | ∀ t < T, ω t ∈ ({(⊥ : SimpleGraph V)} : Set _)} := by
    intro T
    have h := markovChainLaw_real_forall_lt_mem_ge hinv
      (measurableSet_singleton (⊥ : SimpleGraph V)) T
    have hdirac : (Measure.dirac (⊥ : SimpleGraph V)).real {(⊥ : SimpleGraph V)} = 1 := by
      simp [Measure.real]
    rw [hdirac] at h
    linarith
  have hnot_le : ∀ T : ℕ, P.real {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (T : ℕ∞)} = 0 := by
    intro T
    let S : Set (ℕ → SimpleGraph V) := {ω | floodingTime ω ≤ (T : ℕ∞)}
    have hmeas : MeasurableSet S := measurableSet_floodingTime_comp_le measurable_id (T : ℕ∞)
    have hdisj : {ω : ℕ → SimpleGraph V | ∀ t < T, ω t ∈ ({(⊥ : SimpleGraph V)} : Set _)} ⊆ Sᶜ := by
      intro ω hω hle
      change floodingTime ω ≤ (T : ℕ∞) at hle
      rw [floodingTime_le_coe_congr (G₂ := fun _ ↦ ⊥) (fun t ht ↦ hω t ht),
        floodingTime_bot_of_nontrivial] at hle
      exact not_le_of_gt (ENat.natCast_lt_top T) hle
    have hcompl_ge : 1 ≤ P.real Sᶜ := (hall T).trans (measureReal_mono hdisj)
    rw [measureReal_compl hmeas, probReal_univ] at hcompl_ge
    have hnn := measureReal_nonneg (μ := P) (s := S)
    linarith
  have hunion_eq : {ω : ℕ → SimpleGraph V | floodingTime ω = ⊤}ᶜ =
      ⋃ T : ℕ, {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (T : ℕ∞)} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hne
      lift floodingTime ω to ℕ using hne with m hm
      exact ⟨m, hm ▸ le_rfl⟩
    · rintro ⟨T, hle⟩ htop
      exact not_le_of_gt (ENat.natCast_lt_top T) (htop ▸ hle)
  have hnull_each : ∀ T : ℕ, P {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (T : ℕ∞)} = 0 :=
    fun T ↦ (measureReal_eq_zero_iff (μ := P)).mp (hnot_le T)
  have hnull_union : P {ω : ℕ → SimpleGraph V | floodingTime ω = ⊤}ᶜ = 0 := by
    rw [hunion_eq]
    exact measure_iUnion_null hnull_each
  have hmeas_top : MeasurableSet {ω : ℕ → SimpleGraph V | floodingTime ω = ⊤} :=
    (measurable_floodingTime_comp (V := V) measurable_id) (measurableSet_singleton ⊤)
  have hzero_compl : P.real {ω : ℕ → SimpleGraph V | floodingTime ω = ⊤}ᶜ = 0 := by
    simp [Measure.real, hnull_union]
  rw [measureReal_compl hmeas_top, probReal_univ] at hzero_compl
  linarith

end MeasurabilityAndStationaryFlooding

end SimpleGraph
