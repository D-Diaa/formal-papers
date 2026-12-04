module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum

import Mathlib.MeasureTheory.Constructions.SimpleGraph
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Monotone Graph-Coupling Transfer and Binomial Domination

This module develops unconditional monotone probability-coupling transfer inequalities and
asymptotic almost-sure (`a.a.s.`) transfer theorems for finite random graphs under standard Lean
axioms:

1. **Two-way and three-way monotone coupling inequalities**: finite-graph real probability transfer
   bounds `ν₁.real A ≤ ν₂.real A + δ` for upper sets `A`, dual bounds `ν₂.real B ≤ ν₁.real B + δ`
   for lower sets `B`, monotone-invariant tail transfer for arbitrary `[Preorder α]`-valued graph
   invariants, and projections of three-way sandwich couplings onto adjacent pairs.
2. **Asymptotic almost-sure (`a.a.s.`) transfer**: transferring `Tendsto ... atTop (nhds 1)` along
   eventually valid two-way couplings, three-way sandwich couplings, and `p₁ ≤ p₂` stochastic
   domination in `G(V, p)`.
3. **Finite witness on `Fin 3`**: an explicit interior three-way monotone coupling on `Fin 3` at
   probabilities `1/4 < 1/2 < 3/4` verifying joint satisfiability of all coupling bounds.

## Main declarations

- `PaperLib.SimpleGraph.coupling_real_upperSet_le`,
  `PaperLib.SimpleGraph.coupling_real_lowerSet_le`,
  `PaperLib.SimpleGraph.sub_le_coupling_real_upperSet`,
  `PaperLib.SimpleGraph.sub_le_coupling_real_lowerSet`,
  `PaperLib.SimpleGraph.sub_le_coupling_real_compl_of_isUpperSet`,
  `PaperLib.SimpleGraph.coupling_real_le_monotone_le`,
  `PaperLib.SimpleGraph.coupling_real_lt_monotone_le`,
  `PaperLib.SimpleGraph.coupling_real_monotone_le_le`,
  `PaperLib.SimpleGraph.coupling_real_monotone_lt_le`.
- `PaperLib.SimpleGraph.coupling3_real_upperSet_le_mid`,
  `PaperLib.SimpleGraph.coupling3_real_upperSet_mid_le`,
  `PaperLib.SimpleGraph.coupling3_real_lowerSet_mid_le`,
  `PaperLib.SimpleGraph.coupling3_real_lowerSet_le_mid`,
  `PaperLib.SimpleGraph.coupling3_real_le_monotone_le_mid`,
  `PaperLib.SimpleGraph.coupling3_real_lt_monotone_le_mid`,
  `PaperLib.SimpleGraph.coupling3_real_monotone_le_mid_le`,
  `PaperLib.SimpleGraph.coupling3_real_monotone_lt_mid_le`.
- `PaperLib.SimpleGraph.binomialRandom_real_mono_of_isLowerSet`,
  `PaperLib.SimpleGraph.tendsto_coupling_upperSet`,
  `PaperLib.SimpleGraph.tendsto_coupling_lowerSet`,
  `PaperLib.SimpleGraph.tendsto_coupling_le_monotone`,
  `PaperLib.SimpleGraph.tendsto_coupling_lt_monotone`,
  `PaperLib.SimpleGraph.tendsto_coupling_monotone_le`,
  `PaperLib.SimpleGraph.tendsto_coupling_monotone_lt`,
  `PaperLib.SimpleGraph.tendsto_coupling3_upperSet_mid`,
  `PaperLib.SimpleGraph.tendsto_coupling3_lowerSet_mid`,
  `PaperLib.SimpleGraph.tendsto_coupling3_le_monotone_mid`,
  `PaperLib.SimpleGraph.tendsto_coupling3_lt_monotone_mid`,
  `PaperLib.SimpleGraph.tendsto_coupling3_monotone_le_mid`,
  `PaperLib.SimpleGraph.tendsto_coupling3_monotone_lt_mid`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_upperSet_of_le`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_lowerSet_of_le`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_le_monotone_of_le`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_lt_monotone_of_le`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_monotone_le_of_le`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_monotone_lt_of_le`,
  `PaperLib.SimpleGraph.tendsto_coupling3_upperSet_of_le`,
  `PaperLib.SimpleGraph.tendsto_coupling3_lowerSet_of_le`,
  `PaperLib.SimpleGraph.tendsto_coupling3_le_monotone_of_le`,
  `PaperLib.SimpleGraph.tendsto_coupling3_lt_monotone_of_le`,
  `PaperLib.SimpleGraph.tendsto_coupling3_monotone_le_of_le`,
  `PaperLib.SimpleGraph.tendsto_coupling3_monotone_lt_of_le`.

## References

- B. Bollobás (2001), *Random Graphs*, 2nd ed., Cambridge University Press,
  doi:10.1017/cbo9780511814068.
- S. Janson, T. Łuczak, and A. Ruciński (2000), *Random Graphs*, John Wiley & Sons,
  doi:10.1002/9781118032718.
- J. H. Kim and V. H. Vu (2004), "Sandwiching random graphs: universality between random graph
  models", *Advances in Mathematics* 188, 444–452, doi:10.1016/j.aim.2003.10.007.
- A. Frieze and M. Karoński (2015), *Introduction to Random Graphs*, Cambridge University Press,
  doi:10.1017/cbo9781316339831.
-/

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Finite-vertex monotone coupling probability inequalities -/

section CouplingInequalities

private lemma isUpperSet_le_monotone {V α : Type*} [Preorder α] {f : SimpleGraph V → α}
    (hf : Monotone f) (t : α) : IsUpperSet {G : SimpleGraph V | t ≤ f G} :=
  fun _ _ hle hG ↦ hG.trans (hf hle)

private lemma isUpperSet_lt_monotone {V α : Type*} [Preorder α] {f : SimpleGraph V → α}
    (hf : Monotone f) (t : α) : IsUpperSet {G : SimpleGraph V | t < f G} :=
  fun _ _ hle hG ↦ lt_of_lt_of_le hG (hf hle)

private lemma isLowerSet_monotone_le {V α : Type*} [Preorder α] {f : SimpleGraph V → α}
    (hf : Monotone f) (t : α) : IsLowerSet {G : SimpleGraph V | f G ≤ t} :=
  fun _ _ hle hG ↦ (hf hle).trans hG

private lemma isLowerSet_monotone_lt {V α : Type*} [Preorder α] {f : SimpleGraph V → α}
    (hf : Monotone f) (t : α) : IsLowerSet {G : SimpleGraph V | f G < t} :=
  fun _ _ hle hG ↦ lt_of_le_of_lt (hf hle) hG

private lemma measurableSet_singleton_simpleGraph {V : Type*} [Finite V] (G₀ : SimpleGraph V) :
    MeasurableSet ({G₀} : Set (SimpleGraph V)) := by
  classical
  cases nonempty_fintype V
  have heq : ({G₀} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V,
        if G₀.Adj u v then {G : SimpleGraph V | G.Adj u v}
        else {G : SimpleGraph V | ¬ G.Adj u v} := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
    refine forall₂_congr fun u v ↦ ?_
    by_cases h : G₀.Adj u v <;> simp [h]
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  have hm_adj : Measurable (fun G : SimpleGraph V ↦ G.Adj u v) :=
    measurable_iff_adj.mp measurable_id u v
  have hadj : MeasurableSet {G : SimpleGraph V | G.Adj u v} :=
    hm_adj (t := {p : Prop | p}) trivial
  split_ifs <;> [exact hadj; exact hadj.compl]

private lemma measurableSet_simpleGraph {V : Type*} [Finite V]
    (A : Set (SimpleGraph V)) : MeasurableSet A := by
  classical
  cases nonempty_fintype V
  have heq : A =
      ⋃ G ∈ (Finset.univ : Finset (SimpleGraph V)).filter (· ∈ A), ({G} : Set _) := by
    ext G; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun G _ ↦ measurableSet_singleton_simpleGraph G

private lemma measurableSet_simpleGraph_prod {V : Type*} [Finite V]
    (S : Set (SimpleGraph V × SimpleGraph V)) : MeasurableSet S := by
  classical
  cases nonempty_fintype V
  have heq : S =
      ⋃ p ∈ (Finset.univ : Finset (SimpleGraph V × SimpleGraph V)).filter (· ∈ S),
        (({p.1} : Set (SimpleGraph V)) ×ˢ ({p.2} : Set (SimpleGraph V))) := by
    ext x; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun p _ ↦
    (measurableSet_singleton_simpleGraph p.1).prod (measurableSet_singleton_simpleGraph p.2)

private lemma measurableSet_simpleGraph_prod3 {V : Type*} [Finite V]
    (S : Set (SimpleGraph V × SimpleGraph V × SimpleGraph V)) : MeasurableSet S := by
  classical
  cases nonempty_fintype V
  have heq : S =
      ⋃ p ∈ (Finset.univ :
          Finset (SimpleGraph V × SimpleGraph V × SimpleGraph V)).filter (· ∈ S),
        (({p.1} : Set (SimpleGraph V)) ×ˢ
          (({p.2.1} : Set (SimpleGraph V)) ×ˢ ({p.2.2} : Set (SimpleGraph V)))) := by
    ext x; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun p _ ↦
    (measurableSet_singleton_simpleGraph p.1).prod
      ((measurableSet_singleton_simpleGraph p.2.1).prod
        (measurableSet_singleton_simpleGraph p.2.2))

/-- **Two-way monotone coupling inequality for upper sets**: if `μ` is a probability coupling on
`SimpleGraph V × SimpleGraph V` with marginals `ν₁, ν₂` and `1 - δ ≤ μ.real {x | x.1 ≤ x.2}`,
then for every upper set `A`, `ν₁.real A ≤ ν₂.real A + δ`. -/
public theorem coupling_real_upperSet_le {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    ν₁.real A ≤ ν₂.real A + δ := by
  let E : Set (SimpleGraph V × SimpleGraph V) := {x | x.1 ≤ x.2}
  have hmA : MeasurableSet A := measurableSet_simpleGraph A
  have hmE : MeasurableSet E := measurableSet_simpleGraph_prod E
  have hsub : Prod.fst ⁻¹' A ⊆ Prod.snd ⁻¹' A ∪ Eᶜ := fun x hx ↦ by
    by_cases hE : x ∈ E
    · exact Or.inl (hA hE hx)
    · exact Or.inr hE
  have h1 : ν₁.real A = μ.real (Prod.fst ⁻¹' A) := by
    rw [← h₁, map_measureReal_apply measurable_fst hmA]
  have h2 : ν₂.real A = μ.real (Prod.snd ⁻¹' A) := by
    rw [← h₂, map_measureReal_apply measurable_snd hmA]
  have hcomp : μ.real Eᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hmE]
    linarith
  calc ν₁.real A
      = μ.real (Prod.fst ⁻¹' A) := h1
    _ ≤ μ.real (Prod.snd ⁻¹' A ∪ Eᶜ) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (Prod.snd ⁻¹' A) + μ.real Eᶜ := measureReal_union_le _ _
    _ ≤ ν₂.real A + δ := by linarith

/-- **Two-way monotone coupling inequality for lower sets**: if `μ` is a probability coupling on
`SimpleGraph V × SimpleGraph V` with marginals `ν₁, ν₂` and `1 - δ ≤ μ.real {x | x.1 ≤ x.2}`,
then for every lower set `A`, `ν₂.real A ≤ ν₁.real A + δ`. -/
public theorem coupling_real_lowerSet_le {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {A : Set (SimpleGraph V)} (hA : IsLowerSet A) :
    ν₂.real A ≤ ν₁.real A + δ := by
  let E : Set (SimpleGraph V × SimpleGraph V) := {x | x.1 ≤ x.2}
  have hmA : MeasurableSet A := measurableSet_simpleGraph A
  have hmE : MeasurableSet E := measurableSet_simpleGraph_prod E
  have hsub : Prod.snd ⁻¹' A ⊆ Prod.fst ⁻¹' A ∪ Eᶜ := fun x hx ↦ by
    by_cases hE : x ∈ E
    · exact Or.inl (hA hE hx)
    · exact Or.inr hE
  have h1 : ν₁.real A = μ.real (Prod.fst ⁻¹' A) := by
    rw [← h₁, map_measureReal_apply measurable_fst hmA]
  have h2 : ν₂.real A = μ.real (Prod.snd ⁻¹' A) := by
    rw [← h₂, map_measureReal_apply measurable_snd hmA]
  have hcomp : μ.real Eᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hmE]
    linarith
  calc ν₂.real A
      = μ.real (Prod.snd ⁻¹' A) := h2
    _ ≤ μ.real (Prod.fst ⁻¹' A ∪ Eᶜ) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (Prod.fst ⁻¹' A) + μ.real Eᶜ := measureReal_union_le _ _
    _ ≤ ν₁.real A + δ := by linarith

/-- Rearranged lower bound for an upper set under a two-way monotone coupling:
`ν₁.real A - δ ≤ ν₂.real A`. -/
public theorem sub_le_coupling_real_upperSet {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    ν₁.real A - δ ≤ ν₂.real A :=
  sub_le_iff_le_add.mpr (coupling_real_upperSet_le h₁ h₂ hδ hA)

/-- Rearranged lower bound for a lower set under a two-way monotone coupling:
`ν₂.real A - δ ≤ ν₁.real A`. -/
public theorem sub_le_coupling_real_lowerSet {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {A : Set (SimpleGraph V)} (hA : IsLowerSet A) :
    ν₂.real A - δ ≤ ν₁.real A :=
  sub_le_iff_le_add.mpr (coupling_real_lowerSet_le h₁ h₂ hδ hA)

/-- Complement form of two-way upper-set coupling: for an upper set `A`,
`ν₂.real Aᶜ - δ ≤ ν₁.real Aᶜ`. -/
public theorem sub_le_coupling_real_compl_of_isUpperSet {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    ν₂.real Aᶜ - δ ≤ ν₁.real Aᶜ :=
  sub_le_coupling_real_lowerSet h₁ h₂ hδ hA.compl

/-- Non-strict lower-tail transfer for a monotone graph invariant under a two-way coupling:
`ν₁.real {G | t ≤ f G} ≤ ν₂.real {G | t ≤ f G} + δ`. -/
public theorem coupling_real_le_monotone_le {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₁.real {G | t ≤ f G} ≤ ν₂.real {G | t ≤ f G} + δ :=
  coupling_real_upperSet_le h₁ h₂ hδ (isUpperSet_le_monotone hf t)

/-- Strict lower-tail transfer for a monotone graph invariant under a two-way coupling:
`ν₁.real {G | t < f G} ≤ ν₂.real {G | t < f G} + δ`. -/
public theorem coupling_real_lt_monotone_le {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₁.real {G | t < f G} ≤ ν₂.real {G | t < f G} + δ :=
  coupling_real_upperSet_le h₁ h₂ hδ (isUpperSet_lt_monotone hf t)

/-- Non-strict upper-tail transfer for a monotone graph invariant under a two-way coupling:
`ν₂.real {G | f G ≤ t} ≤ ν₁.real {G | f G ≤ t} + δ`. -/
public theorem coupling_real_monotone_le_le {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₂.real {G | f G ≤ t} ≤ ν₁.real {G | f G ≤ t} + δ :=
  coupling_real_lowerSet_le h₁ h₂ hδ (isLowerSet_monotone_le hf t)

/-- Strict upper-tail transfer for a monotone graph invariant under a two-way coupling:
`ν₂.real {G | f G < t} ≤ ν₁.real {G | f G < t} + δ`. -/
public theorem coupling_real_monotone_lt_le {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map Prod.snd = ν₂)
    {δ : ℝ} (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V | x.1 ≤ x.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₂.real {G | f G < t} ≤ ν₁.real {G | f G < t} + δ :=
  coupling_real_lowerSet_le h₁ h₂ hδ (isLowerSet_monotone_lt hf t)

private lemma coupling3_proj12 {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map (fun x ↦ x.2.1) = ν₂)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2}) :
    let π₁₂ : SimpleGraph V × SimpleGraph V × SimpleGraph V → SimpleGraph V × SimpleGraph V :=
      fun x ↦ (x.1, x.2.1)
    IsProbabilityMeasure (μ.map π₁₂) ∧
      (μ.map π₁₂).map Prod.fst = ν₁ ∧
      (μ.map π₁₂).map Prod.snd = ν₂ ∧
      1 - δ ≤ (μ.map π₁₂).real {y : SimpleGraph V × SimpleGraph V | y.1 ≤ y.2} := by
  intro π₁₂
  have hπ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hprob : IsProbabilityMeasure (μ.map π₁₂) :=
    ⟨by rw [Measure.map_apply hπ .univ, Set.preimage_univ, measure_univ]⟩
  have hm₁ : (μ.map π₁₂).map Prod.fst = ν₁ := by
    rw [Measure.map_map measurable_fst hπ]
    exact h₁
  have hm₂ : (μ.map π₁₂).map Prod.snd = ν₂ := by
    rw [Measure.map_map measurable_snd hπ]
    exact h₂
  have hcoupl : 1 - δ ≤ (μ.map π₁₂).real {y : SimpleGraph V × SimpleGraph V | y.1 ≤ y.2} := by
    rw [map_measureReal_apply hπ (measurableSet_simpleGraph_prod _)]
    refine hδ.trans (measureReal_mono (fun x hx ↦ hx.1) (measure_ne_top _ _))
  exact ⟨hprob, hm₁, hm₂, hcoupl⟩

private lemma coupling3_proj23 {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₂ ν₃ : Measure (SimpleGraph V)}
    (h₂ : μ.map (fun x ↦ x.2.1) = ν₂) (h₃ : μ.map (fun x ↦ x.2.2) = ν₃)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2}) :
    IsProbabilityMeasure (μ.map Prod.snd) ∧
      (μ.map Prod.snd).map Prod.fst = ν₂ ∧
      (μ.map Prod.snd).map Prod.snd = ν₃ ∧
      1 - δ ≤ (μ.map Prod.snd).real {y : SimpleGraph V × SimpleGraph V | y.1 ≤ y.2} := by
  have hprob : IsProbabilityMeasure (μ.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd .univ, Set.preimage_univ, measure_univ]⟩
  have hm₂ : (μ.map Prod.snd).map Prod.fst = ν₂ := by
    rw [Measure.map_map measurable_fst measurable_snd]
    exact h₂
  have hm₃ : (μ.map Prod.snd).map Prod.snd = ν₃ := by
    rw [Measure.map_map measurable_snd measurable_snd]
    exact h₃
  have hcoupl : 1 - δ ≤ (μ.map Prod.snd).real {y : SimpleGraph V × SimpleGraph V | y.1 ≤ y.2} := by
    rw [map_measureReal_apply measurable_snd (measurableSet_simpleGraph_prod _)]
    refine hδ.trans (measureReal_mono (fun x hx ↦ hx.2) (measure_ne_top _ _))
  exact ⟨hprob, hm₂, hm₃, hcoupl⟩

/-- **Three-way coupling upper-set bound (left to middle)**: `ν₁.real A ≤ ν₂.real A + δ`. -/
public theorem coupling3_real_upperSet_le_mid {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map (fun x ↦ x.2.1) = ν₂)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    ν₁.real A ≤ ν₂.real A + δ := by
  obtain ⟨_, hm₁, hm₂, hc⟩ := coupling3_proj12 h₁ h₂ hδ
  exact coupling_real_upperSet_le hm₁ hm₂ hc hA

/-- **Three-way coupling upper-set bound (middle to right)**: `ν₂.real A ≤ ν₃.real A + δ`. -/
public theorem coupling3_real_upperSet_mid_le {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₂ ν₃ : Measure (SimpleGraph V)}
    (h₂ : μ.map (fun x ↦ x.2.1) = ν₂) (h₃ : μ.map (fun x ↦ x.2.2) = ν₃)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) :
    ν₂.real A ≤ ν₃.real A + δ := by
  obtain ⟨_, hm₂, hm₃, hc⟩ := coupling3_proj23 h₂ h₃ hδ
  exact coupling_real_upperSet_le hm₂ hm₃ hc hA

/-- **Three-way coupling lower-set bound (middle to left)**: `ν₂.real A ≤ ν₁.real A + δ`. -/
public theorem coupling3_real_lowerSet_mid_le {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map (fun x ↦ x.2.1) = ν₂)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {A : Set (SimpleGraph V)} (hA : IsLowerSet A) :
    ν₂.real A ≤ ν₁.real A + δ := by
  obtain ⟨_, hm₁, hm₂, hc⟩ := coupling3_proj12 h₁ h₂ hδ
  exact coupling_real_lowerSet_le hm₁ hm₂ hc hA

/-- **Three-way coupling lower-set bound (right to middle)**: `ν₃.real A ≤ ν₂.real A + δ`. -/
public theorem coupling3_real_lowerSet_le_mid {V : Type*} [Finite V]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₂ ν₃ : Measure (SimpleGraph V)}
    (h₂ : μ.map (fun x ↦ x.2.1) = ν₂) (h₃ : μ.map (fun x ↦ x.2.2) = ν₃)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {A : Set (SimpleGraph V)} (hA : IsLowerSet A) :
    ν₃.real A ≤ ν₂.real A + δ := by
  obtain ⟨_, hm₂, hm₃, hc⟩ := coupling3_proj23 h₂ h₃ hδ
  exact coupling_real_lowerSet_le hm₂ hm₃ hc hA

/-- Three-way coupling non-strict lower-tail transfer (`ν₁` to `ν₂`):
`ν₁.real {G | t ≤ f G} ≤ ν₂.real {G | t ≤ f G} + δ`. -/
public theorem coupling3_real_le_monotone_le_mid {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map (fun x ↦ x.2.1) = ν₂)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₁.real {G | t ≤ f G} ≤ ν₂.real {G | t ≤ f G} + δ :=
  coupling3_real_upperSet_le_mid h₁ h₂ hδ (isUpperSet_le_monotone hf t)

/-- Three-way coupling strict lower-tail transfer (`ν₁` to `ν₂`):
`ν₁.real {G | t < f G} ≤ ν₂.real {G | t < f G} + δ`. -/
public theorem coupling3_real_lt_monotone_le_mid {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₁ ν₂ : Measure (SimpleGraph V)}
    (h₁ : μ.map Prod.fst = ν₁) (h₂ : μ.map (fun x ↦ x.2.1) = ν₂)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₁.real {G | t < f G} ≤ ν₂.real {G | t < f G} + δ :=
  coupling3_real_upperSet_le_mid h₁ h₂ hδ (isUpperSet_lt_monotone hf t)

/-- Three-way coupling non-strict upper-tail transfer (`ν₃` to `ν₂`):
`ν₃.real {G | f G ≤ t} ≤ ν₂.real {G | f G ≤ t} + δ`. -/
public theorem coupling3_real_monotone_le_mid_le {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₂ ν₃ : Measure (SimpleGraph V)}
    (h₂ : μ.map (fun x ↦ x.2.1) = ν₂) (h₃ : μ.map (fun x ↦ x.2.2) = ν₃)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₃.real {G | f G ≤ t} ≤ ν₂.real {G | f G ≤ t} + δ :=
  coupling3_real_lowerSet_le_mid h₂ h₃ hδ (isLowerSet_monotone_le hf t)

/-- Three-way coupling strict upper-tail transfer (`ν₃` to `ν₂`):
`ν₃.real {G | f G < t} ≤ ν₂.real {G | f G < t} + δ`. -/
public theorem coupling3_real_monotone_lt_mid_le {V α : Type*} [Finite V] [Preorder α]
    {μ : Measure (SimpleGraph V × SimpleGraph V × SimpleGraph V)} [IsProbabilityMeasure μ]
    {ν₂ ν₃ : Measure (SimpleGraph V)}
    (h₂ : μ.map (fun x ↦ x.2.1) = ν₂) (h₃ : μ.map (fun x ↦ x.2.2) = ν₃)
    {δ : ℝ}
    (hδ : 1 - δ ≤ μ.real {x : SimpleGraph V × SimpleGraph V × SimpleGraph V |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
    {f : SimpleGraph V → α} (hf : Monotone f) (t : α) :
    ν₃.real {G | f G < t} ≤ ν₂.real {G | f G < t} + δ :=
  coupling3_real_lowerSet_le_mid h₂ h₃ hδ (isLowerSet_monotone_lt hf t)

end CouplingInequalities

/-! ### 2. Asymptotic almost-sure (`a.a.s.`) coupling transfer and `G(V, p)` monotonicity -/

section AsymptoticTransfer

/-- **Antitonicity of decreasing graph properties in `G(V, p)`**: on any finite vertex type `V`,
if `A` is a lower set in `SimpleGraph V` and `p ≤ q` in `[0, 1]`, then
`(G(V, q)).real A ≤ (G(V, p)).real A`. -/
public theorem binomialRandom_real_mono_of_isLowerSet {V : Type*} [Finite V]
    {A : Set (SimpleGraph V)} (hA : IsLowerSet A) {p q : unitInterval} (hpq : p ≤ q) :
    (G(V, q)).real A ≤ (G(V, p)).real A := by
  have hm : MeasurableSet A := measurableSet_simpleGraph A
  have hcompl := binomialRandom_real_mono_of_isUpperSet (V := V) hA.compl hpq
  rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm] at hcompl
  linarith

/-- **Asymptotic upper-set transfer across a two-way coupling**: if `A n` is an upper set
eventually, `μ n` are eventually probability couplings with marginals `ν₁ n` and `ν₂ n`,
`(ν₁ n).real (A n) → 1`, and `(μ n).real {x | x.1 ≤ x.2} → 1`, then
`(ν₂ n).real (A n) → 1`. -/
public theorem tendsto_coupling_upperSet {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map Prod.snd = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2})
      atTop (nhds 1))
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsUpperSet (A n))
    (hlim : Tendsto (fun n ↦ (ν₁ n).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real (A n)) atTop (nhds 1) := by
  let δ : ℕ → ℝ := fun n ↦
    1 - (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2}
  have hδ : Tendsto δ atTop (nhds 0) := by
    simpa [δ] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcoupl
  have hlo : Tendsto (fun n ↦ (ν₁ n).real (A n) - δ n) atTop (nhds 1) := by
    simpa using hlim.sub hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hμ, h₁, h₂, hA] with n hnμ hn₁ hn₂ hnA
    exact sub_le_coupling_real_upperSet hn₁ hn₂ (by simp [δ]) hnA
  · filter_upwards [hμ, h₂] with n hnμ hn₂
    have hprob₂ : IsProbabilityMeasure (ν₂ n) := by
      rw [← hn₂]
      exact ⟨by rw [Measure.map_apply measurable_snd .univ, Set.preimage_univ, measure_univ]⟩
    exact measureReal_le_one

/-- **Asymptotic lower-set transfer across a two-way coupling**: if `A n` is a lower set
eventually, `μ n` are eventually probability couplings with marginals `ν₁ n` and `ν₂ n`,
`(ν₂ n).real (A n) → 1`, and `(μ n).real {x | x.1 ≤ x.2} → 1`, then
`(ν₁ n).real (A n) → 1`. -/
public theorem tendsto_coupling_lowerSet {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map Prod.snd = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2})
      atTop (nhds 1))
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsLowerSet (A n))
    (hlim : Tendsto (fun n ↦ (ν₂ n).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₁ n).real (A n)) atTop (nhds 1) := by
  let δ : ℕ → ℝ := fun n ↦
    1 - (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2}
  have hδ : Tendsto δ atTop (nhds 0) := by
    simpa [δ] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcoupl
  have hlo : Tendsto (fun n ↦ (ν₂ n).real (A n) - δ n) atTop (nhds 1) := by
    simpa using hlim.sub hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hμ, h₁, h₂, hA] with n hnμ hn₁ hn₂ hnA
    exact sub_le_coupling_real_lowerSet hn₁ hn₂ (by simp [δ]) hnA
  · filter_upwards [hμ, h₁] with n hnμ hn₁
    have hprob₁ : IsProbabilityMeasure (ν₁ n) := by
      rw [← hn₁]
      exact ⟨by rw [Measure.map_apply measurable_fst .univ, Set.preimage_univ, measure_univ]⟩
    exact measureReal_le_one

/-- Asymptotic non-strict lower-tail transfer for a monotone graph invariant across an
eventually valid two-way coupling (`ν₁` to `ν₂`). -/
public theorem tendsto_coupling_le_monotone {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map Prod.snd = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₁ n).real {G | t n ≤ f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real {G | t n ≤ f n G}) atTop (nhds 1) :=
  tendsto_coupling_upperSet hμ h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isUpperSet_le_monotone hfn (t n)) hlim

/-- Asymptotic strict lower-tail transfer for a monotone graph invariant across an eventually
valid two-way coupling (`ν₁` to `ν₂`). -/
public theorem tendsto_coupling_lt_monotone {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map Prod.snd = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₁ n).real {G | t n < f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real {G | t n < f n G}) atTop (nhds 1) :=
  tendsto_coupling_upperSet hμ h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isUpperSet_lt_monotone hfn (t n)) hlim

/-- Asymptotic non-strict upper-tail transfer for a monotone graph invariant across an
eventually valid two-way coupling (`ν₂` to `ν₁`). -/
public theorem tendsto_coupling_monotone_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map Prod.snd = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₂ n).real {G | f n G ≤ t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₁ n).real {G | f n G ≤ t n}) atTop (nhds 1) :=
  tendsto_coupling_lowerSet hμ h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isLowerSet_monotone_le hfn (t n)) hlim

/-- Asymptotic strict upper-tail transfer for a monotone graph invariant across an eventually
valid two-way coupling (`ν₂` to `ν₁`). -/
public theorem tendsto_coupling_monotone_lt {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map Prod.snd = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) | x.1 ≤ x.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₂ n).real {G | f n G < t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₁ n).real {G | f n G < t n}) atTop (nhds 1) :=
  tendsto_coupling_lowerSet hμ h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isLowerSet_monotone_lt hfn (t n)) hlim

private lemma tendsto_coupling3_proj12 {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1)) :
    (∀ᶠ n in atTop, IsProbabilityMeasure ((μ n).map
        (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
          (x.1, x.2.1)))) ∧
      (∀ᶠ n in atTop, ((μ n).map
        (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
          (x.1, x.2.1))).map Prod.fst = ν₁ n) ∧
      (∀ᶠ n in atTop, ((μ n).map
        (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
          (x.1, x.2.1))).map Prod.snd = ν₂ n) ∧
      Tendsto (fun n ↦ ((μ n).map
        (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
          (x.1, x.2.1))).real
        {y : SimpleGraph (V n) × SimpleGraph (V n) | y.1 ≤ y.2}) atTop (nhds 1) := by
  have hπ : ∀ n, Measurable
      (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦ (x.1, x.2.1)) :=
    fun _ ↦ measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure
      ((μ n).map (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
        (x.1, x.2.1))) := hμ.mono fun n hnμ ↦
    ⟨by rw [Measure.map_apply (hπ n) .univ, Set.preimage_univ, measure_univ]⟩
  have hm₁ : ∀ᶠ n in atTop, ((μ n).map
      (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
        (x.1, x.2.1))).map Prod.fst = ν₁ n := h₁.mono fun n hn₁ ↦ by
    rw [Measure.map_map measurable_fst (hπ n)]
    exact hn₁
  have hm₂ : ∀ᶠ n in atTop, ((μ n).map
      (fun x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) ↦
        (x.1, x.2.1))).map Prod.snd = ν₂ n := h₂.mono fun n hn₂ ↦ by
    rw [Measure.map_map measurable_snd (hπ n)]
    exact hn₂
  refine ⟨hprob, hm₁, hm₂, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcoupl tendsto_const_nhds ?_ ?_
  · filter_upwards [hμ] with n hnμ
    rw [map_measureReal_apply (hπ n) (measurableSet_simpleGraph_prod _)]
    exact measureReal_mono (fun x hx ↦ hx.1) (measure_ne_top _ _)
  · filter_upwards [hprob] with n hpn
    exact measureReal_le_one

private lemma tendsto_coupling3_proj23 {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₂ ν₃ : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = ν₃ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1)) :
    (∀ᶠ n in atTop, IsProbabilityMeasure ((μ n).map Prod.snd)) ∧
      (∀ᶠ n in atTop, ((μ n).map Prod.snd).map Prod.fst = ν₂ n) ∧
      (∀ᶠ n in atTop, ((μ n).map Prod.snd).map Prod.snd = ν₃ n) ∧
      Tendsto (fun n ↦ ((μ n).map Prod.snd).real
        {y : SimpleGraph (V n) × SimpleGraph (V n) | y.1 ≤ y.2}) atTop (nhds 1) := by
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure ((μ n).map Prod.snd) :=
    hμ.mono fun n hnμ ↦
      ⟨by rw [Measure.map_apply measurable_snd .univ, Set.preimage_univ, measure_univ]⟩
  have hm₂ : ∀ᶠ n in atTop, ((μ n).map Prod.snd).map Prod.fst = ν₂ n :=
    h₂.mono fun n hn₂ ↦ by
      rw [Measure.map_map measurable_fst measurable_snd]
      exact hn₂
  have hm₃ : ∀ᶠ n in atTop, ((μ n).map Prod.snd).map Prod.snd = ν₃ n :=
    h₃.mono fun n hn₃ ↦ by
      rw [Measure.map_map measurable_snd measurable_snd]
      exact hn₃
  refine ⟨hprob, hm₂, hm₃, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcoupl tendsto_const_nhds ?_ ?_
  · filter_upwards [hμ] with n hnμ
    rw [map_measureReal_apply measurable_snd (measurableSet_simpleGraph_prod _)]
    exact measureReal_mono (fun x hx ↦ hx.2) (measure_ne_top _ _)
  · filter_upwards [hprob] with n hpn
    exact measureReal_le_one

/-- **Asymptotic upper-set transfer across a three-way sandwich coupling** (`ν₁` to `ν₂`). -/
public theorem tendsto_coupling3_upperSet_mid {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsUpperSet (A n))
    (hlim : Tendsto (fun n ↦ (ν₁ n).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real (A n)) atTop (nhds 1) := by
  obtain ⟨hp, hm₁, hm₂, hc⟩ := tendsto_coupling3_proj12 hμ h₁ h₂ hcoupl
  exact tendsto_coupling_upperSet hp hm₁ hm₂ hc hA hlim

/-- **Asymptotic lower-set transfer across a three-way sandwich coupling** (`ν₃` to `ν₂`). -/
public theorem tendsto_coupling3_lowerSet_mid {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₂ ν₃ : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = ν₃ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsLowerSet (A n))
    (hlim : Tendsto (fun n ↦ (ν₃ n).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real (A n)) atTop (nhds 1) := by
  obtain ⟨hp, hm₂, hm₃, hc⟩ := tendsto_coupling3_proj23 hμ h₂ h₃ hcoupl
  exact tendsto_coupling_lowerSet hp hm₂ hm₃ hc hA hlim

/-- Asymptotic non-strict lower-tail transfer for a monotone graph invariant across an
eventually valid three-way sandwich coupling (`ν₁` to `ν₂`). -/
public theorem tendsto_coupling3_le_monotone_mid {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₁ n).real {G | t n ≤ f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real {G | t n ≤ f n G}) atTop (nhds 1) :=
  tendsto_coupling3_upperSet_mid hμ h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isUpperSet_le_monotone hfn (t n)) hlim

/-- Asymptotic strict lower-tail transfer for a monotone graph invariant across an eventually
valid three-way sandwich coupling (`ν₁` to `ν₂`). -/
public theorem tendsto_coupling3_lt_monotone_mid {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₁ ν₂ : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = ν₁ n)
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₁ n).real {G | t n < f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real {G | t n < f n G}) atTop (nhds 1) :=
  tendsto_coupling3_upperSet_mid hμ h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isUpperSet_lt_monotone hfn (t n)) hlim

/-- Asymptotic non-strict upper-tail transfer for a monotone graph invariant across an
eventually valid three-way sandwich coupling (`ν₃` to `ν₂`). -/
public theorem tendsto_coupling3_monotone_le_mid {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₂ ν₃ : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = ν₃ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₃ n).real {G | f n G ≤ t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real {G | f n G ≤ t n}) atTop (nhds 1) :=
  tendsto_coupling3_lowerSet_mid hμ h₂ h₃ hcoupl
    (hf.mono fun n hfn ↦ isLowerSet_monotone_le hfn (t n)) hlim

/-- Asymptotic strict upper-tail transfer for a monotone graph invariant across an eventually
valid three-way sandwich coupling (`ν₃` to `ν₂`). -/
public theorem tendsto_coupling3_monotone_lt_mid {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {ν₂ ν₃ : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν₂ n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = ν₃ n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (ν₃ n).real {G | f n G < t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν₂ n).real {G | f n G < t n}) atTop (nhds 1) :=
  tendsto_coupling3_lowerSet_mid hμ h₂ h₃ hcoupl
    (hf.mono fun n hfn ↦ isLowerSet_monotone_lt hfn (t n)) hlim

/-- **Asymptotic upper-set monotonicity in `G(V, p)`**: if `p₁ n ≤ p₂ n` eventually and `A n`
is an upper set eventually, then `(G(V n, p₁ n)).real (A n) → 1` implies
`(G(V n, p₂ n)).real (A n) → 1`. -/
public theorem tendsto_binomialRandom_real_upperSet_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {p₁ p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsUpperSet (A n))
    (hlim : Tendsto (fun n ↦ (G(V n, p₁ n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(V n, p₂ n)).real (A n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hp, hA] with n hpn hnA
    exact binomialRandom_real_mono_of_isUpperSet hnA hpn
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one

/-- **Asymptotic lower-set antitonicity in `G(V, p)`**: if `p₁ n ≤ p₂ n` eventually and `A n`
is a lower set eventually, then `(G(V n, p₂ n)).real (A n) → 1` implies
`(G(V n, p₁ n)).real (A n) → 1`. -/
public theorem tendsto_binomialRandom_real_lowerSet_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {p₁ p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsLowerSet (A n))
    (hlim : Tendsto (fun n ↦ (G(V n, p₂ n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(V n, p₁ n)).real (A n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hp, hA] with n hpn hnA
    exact binomialRandom_real_mono_of_isLowerSet hnA hpn
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one

/-- Asymptotic non-strict lower-tail monotonicity in `G(V, p)` when `p₁ n ≤ p₂ n` eventually. -/
public theorem tendsto_binomialRandom_real_le_monotone_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {p₁ p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₁ n)).real {G | t n ≤ f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(V n, p₂ n)).real {G | t n ≤ f n G}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_upperSet_of_le hp
    (hf.mono fun n hfn ↦ isUpperSet_le_monotone hfn (t n)) hlim

/-- Asymptotic strict lower-tail monotonicity in `G(V, p)` when `p₁ n ≤ p₂ n` eventually. -/
public theorem tendsto_binomialRandom_real_lt_monotone_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {p₁ p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₁ n)).real {G | t n < f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(V n, p₂ n)).real {G | t n < f n G}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_upperSet_of_le hp
    (hf.mono fun n hfn ↦ isUpperSet_lt_monotone hfn (t n)) hlim

/-- Asymptotic non-strict upper-tail antitonicity in `G(V, p)` when `p₁ n ≤ p₂ n` eventually. -/
public theorem tendsto_binomialRandom_real_monotone_le_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {p₁ p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₂ n)).real {G | f n G ≤ t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(V n, p₁ n)).real {G | f n G ≤ t n}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_lowerSet_of_le hp
    (hf.mono fun n hfn ↦ isLowerSet_monotone_le hfn (t n)) hlim

/-- Asymptotic strict upper-tail antitonicity in `G(V, p)` when `p₁ n ≤ p₂ n` eventually. -/
public theorem tendsto_binomialRandom_real_monotone_lt_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {p₁ p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₂ n)).real {G | f n G < t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(V n, p₁ n)).real {G | f n G < t n}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_lowerSet_of_le hp
    (hf.mono fun n hfn ↦ isLowerSet_monotone_lt hfn (t n)) hlim

/-- **Bridged upper-set transfer from `G(V, p₁)` through an eventually valid three-way sandwich
coupling**: combines `p₁ n ≤ pMinus n` with a three-way coupling whose left marginal is
eventually `G(V n, pMinus n)`. -/
public theorem tendsto_coupling3_upperSet_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {p₁ pMinus : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ pMinus n)
    {ν : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = G(V n, pMinus n))
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsUpperSet (A n))
    (hlim : Tendsto (fun n ↦ (G(V n, p₁ n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν n).real (A n)) atTop (nhds 1) :=
  tendsto_coupling3_upperSet_mid hμ h₁ h₂ hcoupl hA
    (tendsto_binomialRandom_real_upperSet_of_le hp hA hlim)

/-- **Bridged lower-set transfer from `G(V, p₂)` through an eventually valid three-way sandwich
coupling**: combines `pPlus n ≤ p₂ n` with a three-way coupling whose right marginal is
eventually `G(V n, pPlus n)`. -/
public theorem tendsto_coupling3_lowerSet_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {pPlus p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, pPlus n ≤ p₂ n)
    {ν : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = G(V n, pPlus n))
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {A : ∀ n, Set (SimpleGraph (V n))} (hA : ∀ᶠ n in atTop, IsLowerSet (A n))
    (hlim : Tendsto (fun n ↦ (G(V n, p₂ n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν n).real (A n)) atTop (nhds 1) :=
  tendsto_coupling3_lowerSet_mid hμ h₂ h₃ hcoupl hA
    (tendsto_binomialRandom_real_lowerSet_of_le hp hA hlim)

/-- Bridged non-strict lower-tail transfer from `G(V, p₁)` through an eventually valid three-way
sandwich coupling when `p₁ n ≤ pMinus n` eventually. -/
public theorem tendsto_coupling3_le_monotone_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {p₁ pMinus : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ pMinus n)
    {ν : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = G(V n, pMinus n))
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₁ n)).real {G | t n ≤ f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν n).real {G | t n ≤ f n G}) atTop (nhds 1) :=
  tendsto_coupling3_upperSet_of_le hμ hp h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isUpperSet_le_monotone hfn (t n)) hlim

/-- Bridged strict lower-tail transfer from `G(V, p₁)` through an eventually valid three-way
sandwich coupling when `p₁ n ≤ pMinus n` eventually. -/
public theorem tendsto_coupling3_lt_monotone_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {p₁ pMinus : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, p₁ n ≤ pMinus n)
    {ν : ∀ n, Measure (SimpleGraph (V n))}
    (h₁ : ∀ᶠ n in atTop, (μ n).map Prod.fst = G(V n, pMinus n))
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν n)
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₁ n)).real {G | t n < f n G}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν n).real {G | t n < f n G}) atTop (nhds 1) :=
  tendsto_coupling3_upperSet_of_le hμ hp h₁ h₂ hcoupl
    (hf.mono fun n hfn ↦ isUpperSet_lt_monotone hfn (t n)) hlim

/-- Bridged non-strict upper-tail transfer from `G(V, p₂)` through an eventually valid three-way
sandwich coupling when `pPlus n ≤ p₂ n` eventually. -/
public theorem tendsto_coupling3_monotone_le_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {pPlus p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, pPlus n ≤ p₂ n)
    {ν : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = G(V n, pPlus n))
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₂ n)).real {G | f n G ≤ t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν n).real {G | f n G ≤ t n}) atTop (nhds 1) :=
  tendsto_coupling3_lowerSet_of_le hμ hp h₂ h₃ hcoupl
    (hf.mono fun n hfn ↦ isLowerSet_monotone_le hfn (t n)) hlim

/-- Bridged strict upper-tail transfer from `G(V, p₂)` through an eventually valid three-way
sandwich coupling when `pPlus n ≤ p₂ n` eventually. -/
public theorem tendsto_coupling3_monotone_lt_of_le {V : ℕ → Type*} [∀ n, Finite (V n)]
    {α : ℕ → Type*} [∀ n, Preorder (α n)]
    {μ : ∀ n, Measure (SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n))}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {pPlus p₂ : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, pPlus n ≤ p₂ n)
    {ν : ∀ n, Measure (SimpleGraph (V n))}
    (h₂ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.1) = ν n)
    (h₃ : ∀ᶠ n in atTop, (μ n).map (fun x ↦ x.2.2) = G(V n, pPlus n))
    (hcoupl : Tendsto (fun n ↦
        (μ n).real {x : SimpleGraph (V n) × SimpleGraph (V n) × SimpleGraph (V n) |
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2})
      atTop (nhds 1))
    {f : ∀ n, SimpleGraph (V n) → α n} (hf : ∀ᶠ n in atTop, Monotone (f n)) (t : ∀ n, α n)
    (hlim : Tendsto (fun n ↦ (G(V n, p₂ n)).real {G | f n G < t n}) atTop (nhds 1)) :
    Tendsto (fun n ↦ (ν n).real {G | f n G < t n}) atTop (nhds 1) :=
  tendsto_coupling3_lowerSet_of_le hμ hp h₂ h₃ hcoupl
    (hf.mono fun n hfn ↦ isLowerSet_monotone_lt hfn (t n)) hlim

end AsymptoticTransfer

/-! ### 3. Concrete `[Nontrivial]` three-way coupling witness on `Fin 3` -/

section Witness

private def fin3EdgeOfIndex : Fin 3 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(0, 2)
  | 2 => s(1, 2)

private lemma fin3EdgeOfIndex_not_isDiag (i : Fin 3) : ¬ (fin3EdgeOfIndex i).IsDiag := by
  fin_cases i <;> decide

private lemma fin3EdgeOfIndex_inj : Function.Injective fin3EdgeOfIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [fin3EdgeOfIndex] at h ⊢

private lemma mem_range_fin3EdgeOfIndex {e : Sym2 (Fin 3)} (he : ¬ e.IsDiag) :
    e ∈ Set.range fin3EdgeOfIndex := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using he
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, by simp [fin3EdgeOfIndex]⟩
  · exact absurd rfl huv
  · exact ⟨2, rfl⟩
  · exact ⟨1, by simp [fin3EdgeOfIndex]⟩
  · exact ⟨2, by simp [fin3EdgeOfIndex]⟩
  · exact absurd rfl huv

private noncomputable def fin3ThresholdGraph (k : ℕ) (ω : Fin 3 → Fin 4) :
    SimpleGraph (Fin 3) :=
  fromEdgeSet {e : Sym2 (Fin 3) | ∃ i : Fin 3, e = fin3EdgeOfIndex i ∧ (ω i).val < k}

private lemma fin3ThresholdGraph_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (ω : Fin 3 → Fin 4) :
    fin3ThresholdGraph k₁ ω ≤ fin3ThresholdGraph k₂ ω :=
  fromEdgeSet_mono fun _ ⟨i, hi, hlt⟩ ↦ ⟨i, hi, lt_of_lt_of_le hlt hk⟩

private lemma fin3ThresholdGraph_eq_iff (k : ℕ) (ω : Fin 3 → Fin 4) (G : SimpleGraph (Fin 3)) :
    fin3ThresholdGraph k ω = G ↔
      ∀ i : Fin 3, ((ω i).val < k ↔ fin3EdgeOfIndex i ∈ G.edgeSet) := by
  classical
  have hdisj : Disjoint {e : Sym2 (Fin 3) | ∃ i : Fin 3, e = fin3EdgeOfIndex i ∧ (ω i).val < k}
      Sym2.diagSet := Set.disjoint_left.mpr fun _ ⟨i, hi, _⟩ ↦ by
    simpa [hi] using fin3EdgeOfIndex_not_isDiag i
  constructor
  · intro h i
    subst h
    rw [fin3ThresholdGraph, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    exact ⟨fun hlt ↦ ⟨i, rfl, hlt⟩, fun ⟨j, hj, hlt⟩ ↦ fin3EdgeOfIndex_inj hj ▸ hlt⟩
  · intro h
    rw [← edgeSet_inj, fin3ThresholdGraph, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    ext e
    constructor
    · rintro ⟨i, rfl, hlt⟩
      exact (h i).mp hlt
    · intro he
      obtain ⟨i, rfl⟩ := mem_range_fin3EdgeOfIndex (G.not_isDiag_of_mem_edgeSet he)
      exact ⟨i, rfl, (h i).mpr he⟩

private lemma card_fin3_edge_filter (k : ℕ) (hk : k ≤ 4) (b : Prop) [Decidable b] :
    (Finset.univ.filter (fun a : Fin 4 ↦ a.val < k ↔ b)).card = if b then k else 4 - k := by
  by_cases hb : b
  · simp only [hb, iff_true, ↓reduceIte]
    have hset : Finset.univ.filter (fun a : Fin 4 ↦ a.val < k) =
        (Finset.range k).attach.map
          ⟨fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩,
            fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun ha ↦ ⟨a.1, ha, rfl⟩, fun ⟨i, hi, hia⟩ ↦ hia ▸ hi⟩
    rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]
  · simp only [hb, iff_false, ↓reduceIte]
    have hcomp : (Finset.univ.filter (fun a : Fin 4 ↦ ¬ a.val < k)).card +
        (Finset.univ.filter (fun a : Fin 4 ↦ a.val < k)).card = 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun a : Fin 4 ↦ a.val < k)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    have hpos : (Finset.univ.filter (fun a : Fin 4 ↦ a.val < k)).card = k := by
      have hset : Finset.univ.filter (fun a : Fin 4 ↦ a.val < k) =
          (Finset.range k).attach.map
            ⟨fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩,
              fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun ha ↦ ⟨a.1, ha, rfl⟩, fun ⟨i, hi, hia⟩ ↦ hia ▸ hi⟩
      rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]
    omega

private lemma fin3_edgeSet_ncard (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = ∑ i : Fin 3, if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else 0 := by
  have hbij : G.edgeSet = fin3EdgeOfIndex '' {i : Fin 3 | fin3EdgeOfIndex i ∈ G.edgeSet} := by
    ext e
    refine ⟨fun he ↦ ?_, fun ⟨i, hi, he⟩ ↦ he ▸ hi⟩
    obtain ⟨i, rfl⟩ := mem_range_fin3EdgeOfIndex (G.not_isDiag_of_mem_edgeSet he)
    exact ⟨i, he, rfl⟩
  have hnc : G.edgeSet.ncard =
      (fin3EdgeOfIndex '' {i : Fin 3 | fin3EdgeOfIndex i ∈ G.edgeSet}).ncard :=
    congrArg Set.ncard hbij
  rw [hnc, Set.ncard_image_of_injective _ fin3EdgeOfIndex_inj, Set.ncard_eq_toFinset_card']
  have hfin : ({i : Fin 3 | fin3EdgeOfIndex i ∈ G.edgeSet}).toFinset =
      Finset.univ.filter (fun i : Fin 3 ↦ fin3EdgeOfIndex i ∈ G.edgeSet) := by
    ext i; simp
  rw [hfin, Finset.card_filter]

private lemma map_fin3ThresholdGraph_uniformOn (k : ℕ) (hk : k ≤ 4) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 → Fin 4))).map (fin3ThresholdGraph k) =
      G(Fin 3, ⟨(k : ℝ) / 4, by positivity, by
        have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        linarith⟩) := by
  classical
  let ν₀ : Measure (Fin 3 → Fin 4) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 → Fin 4))
  let p : unitInterval := ⟨(k : ℝ) / 4, by positivity, by
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    linarith⟩
  have hprob₀ : IsProbabilityMeasure ν₀ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine Measure.ext_of_measureReal_singleton fun G ↦ ?_
  rw [map_measureReal_apply (Measurable.of_discrete) (measurableSet_singleton_simpleGraph G)]
  have hpre : fin3ThresholdGraph k ⁻¹' {G} =
      ((Fintype.piFinset fun i : Fin 3 ↦
          Finset.univ.filter (fun a : Fin 4 ↦ a.val < k ↔ fin3EdgeOfIndex i ∈ G.edgeSet) :
        Finset (Fin 3 → Fin 4)) : Set (Fin 3 → Fin 4)) := by
    ext ω
    simp [fin3ThresholdGraph_eq_iff]
  rw [hpre, measureReal_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finset' (Finset.measurableSet _), Fintype.card_piFinset,
    Fintype.card_fun, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_prod]
  simp_rw [card_fin3_edge_filter k hk]
  have hm : G.edgeSet.ncard ≤ 3 := by
    rw [fin3_edgeSet_ncard]
    calc ∑ i : Fin 3, (if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else 0)
        ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = 3 := by simp
  have hpow :
      (∏ i : Fin 3, ((if fin3EdgeOfIndex i ∈ G.edgeSet then k else 4 - k : ℕ) : ℝ)) =
        (k : ℝ) ^ G.edgeSet.ncard * (4 - (k : ℝ)) ^ (3 - G.edgeSet.ncard) := by
    have hpart : ∀ i : Fin 3,
        ((if fin3EdgeOfIndex i ∈ G.edgeSet then k else 4 - k : ℕ) : ℝ) =
          (if fin3EdgeOfIndex i ∈ G.edgeSet then (k : ℝ) else 1) *
          (if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else 4 - (k : ℝ)) := fun i ↦ by
      by_cases hi : fin3EdgeOfIndex i ∈ G.edgeSet
      · simp [hi]
      · simp only [hi, ↓reduceIte, one_mul]
        rw [Nat.cast_sub hk]; norm_num
    simp_rw [hpart, Finset.prod_mul_distrib]
    have hk_pow : (∏ i : Fin 3, if fin3EdgeOfIndex i ∈ G.edgeSet then (k : ℝ) else 1) =
        (k : ℝ) ^ G.edgeSet.ncard := by
      have h1 : ∀ i : Fin 3, (if fin3EdgeOfIndex i ∈ G.edgeSet then (k : ℝ) else 1) =
          (k : ℝ) ^ (if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else 0) := fun i ↦ by
        split_ifs <;> simp
      simp_rw [h1, Finset.prod_pow_eq_pow_sum, fin3_edgeSet_ncard]
    have h4_pow : (∏ i : Fin 3, if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else (4 - (k : ℝ))) =
        (4 - (k : ℝ)) ^ (3 - G.edgeSet.ncard) := by
      have h2 : ∀ i : Fin 3, (if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else (4 - (k : ℝ))) =
          (4 - (k : ℝ)) ^ (if fin3EdgeOfIndex i ∈ G.edgeSet then 0 else 1) := fun i ↦ by
        split_ifs <;> simp
      simp_rw [h2, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum : (∑ i : Fin 3, if fin3EdgeOfIndex i ∈ G.edgeSet then 0 else 1) +
          (∑ i : Fin 3, if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else 0) = 3 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin 3,
              ((if fin3EdgeOfIndex i ∈ G.edgeSet then 0 else 1) +
                if fin3EdgeOfIndex i ∈ G.edgeSet then 1 else 0)
            = ∑ _i : Fin 3, 1 := Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
          _ = 3 := by simp
      rw [fin3_edgeSet_ncard]; omega
    rw [hk_pow, h4_pow]
  rw [hpow, binomialRandom_real_singleton]
  have hchoose : Nat.choose 3 2 = 3 := by decide
  have hden : ((4 ^ 3 : ℕ) : ℝ) = (4 : ℝ) ^ G.edgeSet.ncard * (4 : ℝ) ^ (3 - G.edgeSet.ncard) := by
    rw [← pow_add, Nat.add_sub_of_le hm]; norm_num
  simp only [Fintype.card_fin]
  rw [hchoose, hden, ← div_mul_div_comm, ← div_pow, ← div_pow,
    one_sub_div (by norm_num : (4 : ℝ) ≠ 0)]

/- Concrete `[Nontrivial]` three-way coupling witness on `Fin 3`: there exist strictly ordered
interior edge probabilities `1/4 < 1/2 < 3/4` and a probability coupling `μ` on
`(SimpleGraph (Fin 3))³` with marginals `G(Fin 3, 1/4)`, `G(Fin 3, 1/2)`, `G(Fin 3, 3/4)`
supported on `{x | x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2}`, strictly ordering the probabilities of the
nontrivial upper set `{G | G.Adj 0 1}` and satisfying all monotone coupling inequalities. -/
example :
    Nontrivial (Fin 3) ∧
    ∃ (p₁ p₂ p₃ : unitInterval)
      (μ : Measure (SimpleGraph (Fin 3) × SimpleGraph (Fin 3) × SimpleGraph (Fin 3))),
      IsProbabilityMeasure μ ∧
      (p₁ : ℝ) = 1 / 4 ∧ (p₂ : ℝ) = 1 / 2 ∧ (p₃ : ℝ) = 3 / 4 ∧
      μ.map Prod.fst = G(Fin 3, p₁) ∧
      μ.map (fun x ↦ x.2.1) = G(Fin 3, p₂) ∧
      μ.map (fun x ↦ x.2.2) = G(Fin 3, p₃) ∧
      μ.real {x : SimpleGraph (Fin 3) × SimpleGraph (Fin 3) × SimpleGraph (Fin 3) |
        x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2} = 1 ∧
      let A : Set (SimpleGraph (Fin 3)) := {G | G.Adj 0 1}
      IsUpperSet A ∧
      (G(Fin 3, p₁)).real A = 1 / 4 ∧
      (G(Fin 3, p₂)).real A = 1 / 2 ∧
      (G(Fin 3, p₃)).real A = 3 / 4 ∧
      (G(Fin 3, p₁)).real A ≤ (G(Fin 3, p₂)).real A + 0 ∧
      (G(Fin 3, p₂)).real A ≤ (G(Fin 3, p₃)).real A + 0 := by
  let p₁ : unitInterval := ⟨(1 : ℝ) / 4, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨(2 : ℝ) / 4, by norm_num, by norm_num⟩
  let p₃ : unitInterval := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
  let ν₀ : Measure (Fin 3 → Fin 4) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 → Fin 4))
  let Φ : (Fin 3 → Fin 4) → SimpleGraph (Fin 3) × SimpleGraph (Fin 3) × SimpleGraph (Fin 3) :=
    fun ω ↦ (fin3ThresholdGraph 1 ω, fin3ThresholdGraph 2 ω, fin3ThresholdGraph 3 ω)
  let μ : Measure (SimpleGraph (Fin 3) × SimpleGraph (Fin 3) × SimpleGraph (Fin 3)) := ν₀.map Φ
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hprob₀ : IsProbabilityMeasure ν₀ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hΦ .univ, Set.preimage_univ, measure_univ]⟩
  have hm₁ : μ.map Prod.fst = G(Fin 3, p₁) := by
    change (ν₀.map Φ).map Prod.fst = G(Fin 3, p₁)
    rw [Measure.map_map measurable_fst hΦ]
    have hc : Prod.fst ∘ Φ = fin3ThresholdGraph 1 := rfl
    rw [hc, map_fin3ThresholdGraph_uniformOn 1 (by omega)]
    exact congrArg (G(Fin 3, ·)) (Subtype.ext (by norm_num [p₁]))
  have hm₂ : μ.map (fun x ↦ x.2.1) = G(Fin 3, p₂) := by
    change (ν₀.map Φ).map (Prod.fst ∘ Prod.snd) = G(Fin 3, p₂)
    rw [Measure.map_map (measurable_fst.comp measurable_snd) hΦ]
    have hc : (Prod.fst ∘ Prod.snd) ∘ Φ = fin3ThresholdGraph 2 := rfl
    rw [hc, map_fin3ThresholdGraph_uniformOn 2 (by omega)]
    exact congrArg (G(Fin 3, ·)) (Subtype.ext (by norm_num [p₂]))
  have hm₃ : μ.map (fun x ↦ x.2.2) = G(Fin 3, p₃) := by
    change (ν₀.map Φ).map (Prod.snd ∘ Prod.snd) = G(Fin 3, p₃)
    rw [Measure.map_map (measurable_snd.comp measurable_snd) hΦ]
    have hc : (Prod.snd ∘ Prod.snd) ∘ Φ = fin3ThresholdGraph 3 := rfl
    rw [hc, map_fin3ThresholdGraph_uniformOn 3 (by omega)]
    exact congrArg (G(Fin 3, ·)) (Subtype.ext (by norm_num [p₃]))
  have hcoupl : μ.real {x : SimpleGraph (Fin 3) × SimpleGraph (Fin 3) × SimpleGraph (Fin 3) |
      x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2} = 1 := by
    rw [map_measureReal_apply hΦ (measurableSet_simpleGraph_prod3 _)]
    have huniv : Φ ⁻¹' {x | x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2} = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Φ]
      exact ⟨fin3ThresholdGraph_mono (by omega) ω, fin3ThresholdGraph_mono (by omega) ω⟩
    rw [huniv]; simp [measureReal_def]
  let A : Set (SimpleGraph (Fin 3)) := {G | G.Adj 0 1}
  have hA_upper : IsUpperSet A := fun _ _ hle hG ↦ hle hG
  have hA_eq : ∀ p : unitInterval, (G(Fin 3, p)).real A = (p : ℝ) := fun p ↦ by
    let H : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1)}
    have hset : A = {G : SimpleGraph (Fin 3) | H ≤ G} := by
      ext G
      simp only [A, Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, H]
      have hdisj : Disjoint ({s(0, 1)} : Set (Sym2 (Fin 3))) Sym2.diagSet := by
        simp [Set.disjoint_singleton_left]
      rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.singleton_subset_iff, mem_edgeSet]
    have hcard : H.edgeSet.ncard = 1 := by
      have hdisj : Disjoint ({s(0, 1)} : Set (Sym2 (Fin 3))) Sym2.diagSet := by
        simp [Set.disjoint_singleton_left]
      simp [H, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    rw [hset, binomialRandom_real_le p (Set.toFinite _), hcard, pow_one]
  refine ⟨inferInstance, p₁, p₂, p₃, μ, hprob, rfl, by norm_num [p₂], rfl, hm₁, hm₂, hm₃,
    hcoupl, hA_upper, hA_eq p₁, ?_, hA_eq p₃,
    coupling3_real_upperSet_le_mid hm₁ hm₂ (by linarith) hA_upper,
    coupling3_real_upperSet_mid_le hm₂ hm₃ (by linarith) hA_upper⟩
  rw [hA_eq p₂]; norm_num [p₂]

end Witness

end PaperLib.SimpleGraph
