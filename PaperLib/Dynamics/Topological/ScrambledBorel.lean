/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Topological.Scrambled
public import PaperLib.SetTheory.Descriptive.BorelHypergraph

/-!
# Borel Hypergraphs of $n$-Scrambled Tuples and Witnesses

This module proves Borel measurability of $n$-ary Li–Yorke and distributional scrambledness on
Polish metric spaces (and second-countable Borel metric spaces), packaged as
`Descriptive.IsBorelHypergraph`, together with positive and negative witnesses:

1. **Scrambled hypergraphs (`Dynamics.scrambledHypergraph`, `Dynamics.distScrambledHypergraph`)**:
   equivalence between hypergraph cliques (`Descriptive.IsHypergraphClique`) and (distributionally)
   $n$-scrambled sets, permutation symmetry (`Descriptive.IsHypergraph`), and Borel measurability
   for arbitrary Borel self-maps on second-countable Borel metric spaces
   (`Dynamics.isBorelHypergraph_scrambledHypergraph`,
   `Dynamics.isBorelHypergraph_distScrambledHypergraph`).
2. **Positive and negative witnesses**:
   nonexistence of scrambled tuples for `id` (`Dynamics.not_isScrambledTuple_id`), and an explicit
   distributionally $2$-scrambled pair for `Dynamics.oneSidedShift Bool`
   (`Dynamics.exists_isDistScrambledSet_oneSidedShift_bool`).

## Main declarations

- `Dynamics.scrambledHypergraph`, `Dynamics.distScrambledHypergraph`,
  `Dynamics.isHypergraph_scrambledHypergraph`, `Dynamics.isHypergraph_distScrambledHypergraph`,
  `Dynamics.isHypergraphClique_scrambledHypergraph_iff`,
  `Dynamics.isHypergraphClique_distScrambledHypergraph_iff`.
- `Dynamics.measurableSet_isProximalTuple`, `Dynamics.measurableSet_isSeparatedTuple`,
  `Dynamics.measurableSet_isDistProximalTuple`, `Dynamics.measurableSet_isDistSeparatedTuple`.
- `Dynamics.isBorelHypergraph_scrambledHypergraph`,
  `Dynamics.isBorelHypergraph_distScrambledHypergraph`.
- `Dynamics.not_isScrambledTuple_id`, `Dynamics.exists_isDistScrambledSet_oneSidedShift_bool`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Set Topology
open scoped Topology

section ScrambledBorelHypergraphs

variable {X : Type*} [MetricSpace X]

/-- The $n$-ary hypergraph of injective $f$-scrambled $n$-tuples on `X`. -/
def scrambledHypergraph (f : X → X) (n : ℕ) : Set (Fin n → X) :=
  {x : Fin n → X | Injective x ∧ IsScrambledTuple f x}

lemma scrambledHypergraph_def (f : X → X) (n : ℕ) :
    scrambledHypergraph f n = {x : Fin n → X | Injective x ∧ IsScrambledTuple f x} := rfl

@[simp, grind =]
lemma mem_scrambledHypergraph_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    x ∈ scrambledHypergraph f n ↔ Injective x ∧ IsScrambledTuple f x := Iff.rfl

/-- The $n$-ary hypergraph of injective distributionally $f$-scrambled $n$-tuples on `X`. -/
def distScrambledHypergraph (f : X → X) (n : ℕ) : Set (Fin n → X) :=
  {x : Fin n → X | Injective x ∧ IsDistScrambledTuple f x}

lemma distScrambledHypergraph_def (f : X → X) (n : ℕ) :
    distScrambledHypergraph f n = {x : Fin n → X | Injective x ∧ IsDistScrambledTuple f x} := rfl

@[simp, grind =]
lemma mem_distScrambledHypergraph_iff {f : X → X} {n : ℕ} {x : Fin n → X} :
    x ∈ distScrambledHypergraph f n ↔ Injective x ∧ IsDistScrambledTuple f x := Iff.rfl

lemma isHypergraph_scrambledHypergraph (f : X → X) (n : ℕ) :
    Descriptive.IsHypergraph n (scrambledHypergraph f n) := by
  refine ⟨fun x hx ↦ hx.1, fun x hx σ ↦ ⟨hx.1.comp σ.injective, ?_⟩⟩
  exact (isScrambledTuple_comp_perm_iff x σ).mpr hx.2

lemma isHypergraph_distScrambledHypergraph (f : X → X) (n : ℕ) :
    Descriptive.IsHypergraph n (distScrambledHypergraph f n) := by
  refine ⟨fun x hx ↦ hx.1, fun x hx σ ↦ ⟨hx.1.comp σ.injective, ?_⟩⟩
  exact (isDistScrambledTuple_comp_perm_iff x σ).mpr hx.2

lemma isHypergraphClique_scrambledHypergraph_iff {f : X → X} {n : ℕ} (hn : 2 ≤ n) {S : Set X} :
    Descriptive.IsHypergraphClique (scrambledHypergraph f n) S ↔ IsNScrambledSet f n S :=
  ⟨fun h ↦ ⟨hn, fun x hx hr ↦ (h x hx hr).2⟩, fun h x hx hr ↦ ⟨hx, h.2 x hx hr⟩⟩

lemma isHypergraphClique_distScrambledHypergraph_iff {f : X → X} {n : ℕ} (hn : 2 ≤ n)
    {S : Set X} :
    Descriptive.IsHypergraphClique (distScrambledHypergraph f n) S ↔ IsDistScrambledSet f n S :=
  ⟨fun h ↦ ⟨hn, fun x hx hr ↦ (h x hx hr).2⟩, fun h x hx hr ↦ ⟨hx, h.2 x hx hr⟩⟩

section BorelMeasurability

variable [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma measurable_upperDist_iterate {f : X → X} (hf : Measurable f) {n : ℕ} (hn : 2 ≤ n)
    (i : ℕ) : Measurable (fun x : Fin n → X ↦ upperDist hn (f^[i] ∘ x)) :=
  (measurable_upperDist (X := X) hn).comp
    (Measurable.of_eval fun j ↦ (hf.iterate i).comp (measurable_pi_apply j))

private lemma measurable_lowerDist_iterate {f : X → X} (hf : Measurable f) {n : ℕ} (hn : 2 ≤ n)
    (i : ℕ) : Measurable (fun x : Fin n → X ↦ lowerDist hn (f^[i] ∘ x)) :=
  (measurable_lowerDist (X := X) hn).comp
    (Measurable.of_eval fun j ↦ (hf.iterate i).comp (measurable_pi_apply j))

omit [MetricSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
private lemma measurable_prefixCard_cast {n : ℕ} (P : ℕ → (Fin n → X) → Prop)
    (hP : ∀ i' : ℕ, MeasurableSet {x : Fin n → X | P i' x}) (i : ℕ) :
    Measurable (fun x : Fin n → X ↦ (prefixCard {i' : ℕ | P i' x} i : ℝ)) := by
  classical
  have heq : (fun x : Fin n → X ↦ (prefixCard {i' : ℕ | P i' x} i : ℝ)) =
      fun x ↦ ∑ i' ∈ Finset.range i, if P i' x then (1 : ℝ) else 0 := by
    ext x
    rw [prefixCard_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [heq]
  refine Finset.measurable_sum _ fun i' _ ↦ ?_
  exact Measurable.ite (hP i') measurable_const measurable_const

/-- Borel measurability of the set of $f$-proximal $n$-tuples on a second-countable Borel
pseudometric space (`2 ≤ n`). -/
theorem measurableSet_isProximalTuple {f : X → X} (hf : Measurable f) {n : ℕ} (hn : 2 ≤ n) :
    MeasurableSet {x : Fin n → X | IsProximalTuple f x} := by
  have heq : {x : Fin n → X | IsProximalTuple f x} =
      ⋂ (k : ℕ) (N : ℕ), ⋃ (i : ℕ) (_ : N ≤ i),
        {x : Fin n → X | upperDist hn (f^[i] ∘ x) < 1 / ((k : ℝ) + 1)} := by
    ext x
    rw [Set.mem_ofPred_eq, isProximalTuple_iff_upperDist hn]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h k N
      exact h (1 / ((k : ℝ) + 1)) (by positivity) N
    · intro h ε hε N
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨i, hiN, hi⟩ := h k N
      exact ⟨i, hiN, hi.trans hk⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_lt (measurable_upperDist_iterate hf hn i) measurable_const

/-- Borel measurability of the set of $f$-separated $n$-tuples on a second-countable Borel
pseudometric space (`2 ≤ n`). -/
theorem measurableSet_isSeparatedTuple {f : X → X} (hf : Measurable f) {n : ℕ} (hn : 2 ≤ n) :
    MeasurableSet {x : Fin n → X | IsSeparatedTuple f x} := by
  have heq : {x : Fin n → X | IsSeparatedTuple f x} =
      ⋃ (m : ℕ), ⋂ (N : ℕ), ⋃ (i : ℕ) (_ : N ≤ i),
        {x : Fin n → X | 1 / ((m : ℝ) + 1) ≤ lowerDist hn (f^[i] ∘ x)} := by
    ext x
    rw [Set.mem_ofPred_eq, isSeparatedTuple_iff_lowerDist hn]
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨ε, hε, h⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      exact ⟨m, fun N ↦ (h N).imp fun i hi ↦ ⟨hi.1, hm.le.trans hi.2⟩⟩
    · rintro ⟨m, h⟩
      exact ⟨1 / ((m : ℝ) + 1), by positivity, h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_le measurable_const (measurable_lowerDist_iterate hf hn i)

private lemma limsup_prefixCard_eq_one_iff (A : Set ℕ) :
    Filter.limsup (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop = 1 ↔
      ∀ k N : ℕ, ∃ i ≥ N, 0 < i ∧
        1 - 1 / ((k : ℝ) + 1) < (prefixCard A i : ℝ) / (i : ℝ) := by
  have hle1 : Filter.limsup (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop ≤ 1 := by
    rw [← upperNaturalDensity_eq_limsup_prefixCard]
    exact upperNaturalDensity_le_one A
  constructor
  · intro h k N
    have hlt : 1 - 1 / ((k : ℝ) + 1) <
        Filter.limsup (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop := by
      rw [h]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hfreq := Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_prefixCard_div A) hlt
    obtain ⟨i, hiN, hi⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
    exact ⟨i, (le_max_left N 1).trans hiN, (le_max_right N 1).trans hiN, hi⟩
  · intro h
    refine le_antisymm hle1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hle : 1 - 1 / ((k : ℝ) + 1) ≤
        Filter.limsup (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop := by
      refine Filter.le_limsup_of_frequently_le ?_ (isBoundedUnder_prefixCard_div A)
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨i, hiN, _, hi⟩ := h k N
      exact ⟨i, hiN, hi.le⟩
    linarith

private lemma liminf_prefixCard_eq_zero_iff (A : Set ℕ) :
    Filter.liminf (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop = 0 ↔
      ∀ k N : ℕ, ∃ i ≥ N, 0 < i ∧
        (prefixCard A i : ℝ) / (i : ℝ) < 1 / ((k : ℝ) + 1) := by
  have hge0 : 0 ≤ Filter.liminf (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop :=
    Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixCard_div_comp A id)
      (Filter.Eventually.of_forall (prefixCard_div_nonneg A))
  constructor
  · intro h k N
    have hlt : Filter.liminf (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop <
        1 / ((k : ℝ) + 1) := by
      rw [h]; positivity
    have hfreq :=
      Filter.frequently_lt_of_liminf_lt (isCoboundedUnder_ge_prefixCard_div_comp A id) hlt
    obtain ⟨i, hiN, hi⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
    exact ⟨i, (le_max_left N 1).trans hiN, (le_max_right N 1).trans hiN, hi⟩
  · intro h
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) hge0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hle : Filter.liminf (fun i : ℕ ↦ (prefixCard A i : ℝ) / (i : ℝ)) Filter.atTop ≤
        1 / ((k : ℝ) + 1) := by
      refine Filter.liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_prefixCard_div_comp A id)
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨i, hiN, _, hi⟩ := h k N
      exact ⟨i, hiN, hi.le⟩
    linarith

/-- Borel measurability of the set of distributionally $f$-proximal $n$-tuples on a
second-countable Borel pseudometric space (`2 ≤ n`). -/
theorem measurableSet_isDistProximalTuple {f : X → X} (hf : Measurable f) {n : ℕ} (hn : 2 ≤ n) :
    MeasurableSet {x : Fin n → X | IsDistProximalTuple f x} := by
  have heq : {x : Fin n → X | IsDistProximalTuple f x} =
      ⋂ (m : ℕ) (k : ℕ) (N : ℕ), ⋃ (i : ℕ) (_ : N ≤ i) (_ : 0 < i),
        {x : Fin n → X | 1 - 1 / ((k : ℝ) + 1) <
          (prefixCard {i' : ℕ | upperDist hn (f^[i'] ∘ x) < 1 / ((m : ℝ) + 1)} i : ℝ) /
            (i : ℝ)} := by
    ext x
    rw [Set.mem_ofPred_eq, isDistProximalTuple_iff_upperDist hn]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h m k N
      have h1 := (limsup_prefixCard_eq_one_iff _).mp
        (by
          rw [← upperNaturalDensity_eq_limsup_prefixCard]
          exact h (1 / ((m : ℝ) + 1)) (by positivity))
      exact h1 k N
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine le_antisymm (upperNaturalDensity_le_one _) ?_
      have hm1 :
          upperNaturalDensity {i' : ℕ | upperDist hn (f^[i'] ∘ x) < 1 / ((m : ℝ) + 1)} = 1 := by
        rw [upperNaturalDensity_eq_limsup_prefixCard]
        exact (limsup_prefixCard_eq_one_iff _).mpr (h m)
      rw [← hm1]
      exact upperNaturalDensity_mono fun i' hi' ↦ (Set.mem_ofPred_eq.mp hi').trans hm
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ ?_
  have hP : ∀ i' : ℕ, MeasurableSet
      {x : Fin n → X | upperDist hn (f^[i'] ∘ x) < 1 / ((m : ℝ) + 1)} := fun i' ↦
    measurableSet_lt (measurable_upperDist_iterate hf hn i') measurable_const
  exact measurableSet_lt measurable_const
    ((measurable_prefixCard_cast _ hP i).div_const (i : ℝ))

/-- Borel measurability of the set of distributionally $f$-separated $n$-tuples on a
second-countable Borel pseudometric space (`2 ≤ n`). -/
theorem measurableSet_isDistSeparatedTuple {f : X → X} (hf : Measurable f) {n : ℕ}
    (hn : 2 ≤ n) :
    MeasurableSet {x : Fin n → X | IsDistSeparatedTuple f x} := by
  have heq : {x : Fin n → X | IsDistSeparatedTuple f x} =
      ⋃ (m : ℕ), ⋂ (k : ℕ) (N : ℕ), ⋃ (i : ℕ) (_ : N ≤ i) (_ : 0 < i),
        {x : Fin n → X |
          (prefixCard {i' : ℕ | lowerDist hn (f^[i'] ∘ x) < 1 / ((m : ℝ) + 1)} i : ℝ) /
            (i : ℝ) < 1 / ((k : ℝ) + 1)} := by
    ext x
    rw [Set.mem_ofPred_eq, isDistSeparatedTuple_iff_lowerDist hn]
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨ε, hε, hlim⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine ⟨m, (liminf_prefixCard_eq_zero_iff _).mp ?_⟩
      refine le_antisymm ?_ (Filter.le_liminf_of_le
        (isCoboundedUnder_ge_prefixCard_div_comp _ id)
        (Filter.Eventually.of_forall (prefixCard_div_nonneg _)))
      rw [← hlim]
      refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ ?_)
        (isBoundedUnder_ge_prefixCard_div_comp _ id)
        (isCoboundedUnder_ge_prefixCard_div_comp _ id)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg i)
      exact Nat.cast_le.mpr (prefixCard_mono (fun i' hi' ↦ (Set.mem_ofPred_eq.mp hi').trans hm) i)
    · rintro ⟨m, h⟩
      exact ⟨1 / ((m : ℝ) + 1), by positivity, (liminf_prefixCard_eq_zero_iff _).mpr h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ ?_
  have hP : ∀ i' : ℕ, MeasurableSet
      {x : Fin n → X | lowerDist hn (f^[i'] ∘ x) < 1 / ((m : ℝ) + 1)} := fun i' ↦
    measurableSet_lt (measurable_lowerDist_iterate hf hn i') measurable_const
  exact measurableSet_lt ((measurable_prefixCard_cast _ hP i).div_const (i : ℝ)) measurable_const

/-- On a second-countable Borel metric space (in particular any Polish metric space),
`scrambledHypergraph f n` is a Borel $n$-ary hypergraph whenever `f` is Borel measurable and
`2 ≤ n`. -/
theorem isBorelHypergraph_scrambledHypergraph [MeasurableEq X] {f : X → X} (hf : Measurable f)
    {n : ℕ} (hn : 2 ≤ n) : Descriptive.IsBorelHypergraph n (scrambledHypergraph f n) := by
  refine ⟨isHypergraph_scrambledHypergraph f n, ?_⟩
  have heq : scrambledHypergraph f n =
      {x : Fin n → X | Injective x} ∩
        ({x : Fin n → X | IsProximalTuple f x} ∩ {x : Fin n → X | IsSeparatedTuple f x}) := by
    ext x
    simp [scrambledHypergraph_def, isScrambledTuple_def]
  rw [heq]
  exact (Descriptive.isBorelHypergraph_injective (X := X) n).measurableSet.inter
    ((measurableSet_isProximalTuple hf hn).inter (measurableSet_isSeparatedTuple hf hn))

/-- On a second-countable Borel metric space (in particular any Polish metric space),
`distScrambledHypergraph f n` is a Borel $n$-ary hypergraph whenever `f` is Borel measurable and
`2 ≤ n`. -/
theorem isBorelHypergraph_distScrambledHypergraph [MeasurableEq X] {f : X → X} (hf : Measurable f)
    {n : ℕ} (hn : 2 ≤ n) : Descriptive.IsBorelHypergraph n (distScrambledHypergraph f n) := by
  refine ⟨isHypergraph_distScrambledHypergraph f n, ?_⟩
  have heq : distScrambledHypergraph f n =
      {x : Fin n → X | Injective x} ∩
        ({x : Fin n → X | IsDistProximalTuple f x} ∩
          {x : Fin n → X | IsDistSeparatedTuple f x}) := by
    ext x
    simp [distScrambledHypergraph_def, isDistScrambledTuple_def]
  rw [heq]
  exact (Descriptive.isBorelHypergraph_injective (X := X) n).measurableSet.inter
    ((measurableSet_isDistProximalTuple hf hn).inter (measurableSet_isDistSeparatedTuple hf hn))

end BorelMeasurability

end ScrambledBorelHypergraphs

section ScrambledWitnesses

/-- Negative witness: the identity map on any pseudometric space admits no scrambled tuple. -/
theorem not_isScrambledTuple_id {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X) :
    ¬ IsScrambledTuple (id : X → X) x := by
  rintro ⟨⟨hn, hprox⟩, ⟨_, ε, hε, hsep⟩⟩
  obtain ⟨i, -, hi⟩ := hprox ε hε 0
  obtain ⟨i', -, hi'⟩ := hsep 0
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j < k := by simp [j, k, Fin.lt_def]
  have h1 : dist (x j) (x k) < ε := by simpa using hi j k hjk
  have h2 : ε ≤ dist (x j) (x k) := by simpa using hi' j k hjk
  exact not_lt_of_ge h2 h1

section OneSidedShiftWitness

attribute [local instance] oneSidedShiftMetricSpace

private def witnessZero : ℕ → Bool := fun _ ↦ false

private noncomputable def witnessSeq : ℕ → Bool := by
  classical
  exact fun m ↦ decide (∃ k : ℕ, Odd k ∧ Nat.factorial k ≤ m ∧ m < Nat.factorial (k + 1))

private lemma witness_even_eq_false {k m : ℕ} (hk : Even k) (h1 : Nat.factorial k ≤ m)
    (h2 : m < Nat.factorial (k + 1)) : witnessSeq m = false := by
  classical
  simp only [witnessSeq, decide_eq_false_iff_not, not_exists, not_and]
  intro j hj hj1 hj2
  have hne : j ≠ k := fun h ↦ (Nat.not_odd_iff_even.mpr hk) (h ▸ hj)
  rcases lt_or_gt_of_ne hne with hjk | hjk
  · have hle : Nat.factorial (j + 1) ≤ Nat.factorial k := Nat.factorial_le hjk
    omega
  · have hle : Nat.factorial (k + 1) ≤ Nat.factorial j := Nat.factorial_le hjk
    omega

private lemma witness_odd_eq_true {k m : ℕ} (hk : Odd k) (h1 : Nat.factorial k ≤ m)
    (h2 : m < Nat.factorial (k + 1)) : witnessSeq m = true := by
  classical
  simp only [witnessSeq, decide_eq_true_eq]
  exact ⟨k, hk, h1, h2⟩

private lemma witnessPair_isDistProximal :
    IsDistProximalTuple (oneSidedShift (A := Bool)) ![witnessZero, witnessSeq] := by
  let x : Fin 2 → (ℕ → Bool) := ![witnessZero, witnessSeq]
  rw [isDistProximalTuple_iff_upperDist le_rfl]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  have hseq :
      Filter.Tendsto (fun k : ℕ ↦ Nat.factorial (2 * k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K ↦
      ⟨K, fun k hk ↦ (by omega : K ≤ 2 * k + 1).trans (Nat.self_le_factorial _)⟩
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  refine le_upperNaturalDensity_of_tendsto_subseq_eventually
    (B := Set.univ) (seq := fun k : ℕ ↦ Nat.factorial (2 * k + 1)) (c := 1) (d := 1)
    (err := fun k : ℕ ↦
      ((Nat.factorial (2 * k) + M : ℕ) : ℝ) / (Nat.factorial (2 * k + 1) : ℝ))
    hseq ?_ ?_ ?_ |>.trans' (by norm_num)
  · refine tendsto_const_nhds.congr' ?_
    refine (Filter.eventually_ge_atTop 1).mono fun k _ ↦ ?_
    dsimp only
    have hpos : (0 : ℝ) < Nat.factorial (2 * k + 1) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [prefixCard_univ, div_self hpos.ne']
  · have hfac : ∀ k : ℕ,
        ((Nat.factorial (2 * k) + M : ℕ) : ℝ) / (Nat.factorial (2 * k + 1) : ℝ) ≤
          ((1 + M : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := fun k ↦ by
      have hpos_f : (0 : ℝ) < Nat.factorial (2 * k) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpos_k : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
      have hfac_eq : (Nat.factorial (2 * k + 1) : ℝ) =
          ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * k)
      rw [hfac_eq, Nat.cast_add, div_le_div_iff₀ (mul_pos hpos_k hpos_f) hpos_k]
      have h1f : (1 : ℝ) ≤ (Nat.factorial (2 * k) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      push_cast
      have hmul : (M : ℝ) * (2 * (k : ℝ) + 1) ≤
          (M : ℝ) * ((2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ)) := by
        have hnonneg : (0 : ℝ) ≤ (M : ℝ) * (2 * (k : ℝ) + 1) := by positivity
        simpa [mul_assoc, mul_left_comm] using le_mul_of_one_le_right hnonneg h1f
      linarith
    refine squeeze_zero (fun k ↦ by positivity) hfac ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat ((1 + M : ℕ) : ℝ)).comp
      (Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun k hk ↦ by omega⟩)
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    let N := Nat.factorial (2 * k + 1)
    let A : Set ℕ := {i : ℕ | upperDist le_rfl ((oneSidedShift (A := Bool))^[i] ∘ x) < ε}
    have hsub : Set.Ico (Nat.factorial (2 * k)) (N - M) ⊆ A ∩ Set.Iio N := by
      intro i ⟨hi1, hi2⟩
      refine ⟨?_, hi2.trans_le (Nat.sub_le N M)⟩
      refine upperDist_lt_iff.mpr fun j l hjl ↦ ?_
      fin_cases j <;> fin_cases l
      · exact absurd hjl (by decide)
      · change dist ((oneSidedShift (A := Bool))^[i] witnessZero)
            ((oneSidedShift (A := Bool))^[i] witnessSeq) < ε
        have hdist : dist ((oneSidedShift (A := Bool))^[i] witnessZero)
            ((oneSidedShift (A := Bool))^[i] witnessSeq) ≤ (1 / 2 : ℝ) ^ M := by
          by_cases heq : (oneSidedShift (A := Bool))^[i] witnessZero =
              (oneSidedShift (A := Bool))^[i] witnessSeq
          · rw [heq, dist_self]; positivity
          · rw [PiNat.dist_eq_of_ne heq]
            refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
            by_contra! hlt
            have hne_diff := PiNat.apply_firstDiff_ne heq
            simp only [oneSidedShift_iterate_apply] at hne_diff
            have hval := witness_even_eq_false (k := 2 * k) (even_two_mul k)
              (by omega) (by dsimp [N] at hi2; omega)
              (m := PiNat.firstDiff ((oneSidedShift (A := Bool))^[i] witnessZero)
                ((oneSidedShift (A := Bool))^[i] witnessSeq) + i)
            simp only [witnessZero] at hne_diff
            exact hne_diff hval.symm
        exact hdist.trans_lt hM
      · exact absurd hjl (by decide)
      · exact absurd hjl (by decide)
    have hcard_le : (N - M) - Nat.factorial (2 * k) ≤ prefixCard A N := by
      calc (N - M) - Nat.factorial (2 * k)
          = (Set.Ico (Nat.factorial (2 * k)) (N - M)).ncard := by
            rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
        _ ≤ (A ∩ Set.Iio N).ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Iio N).subset Set.inter_subset_right)
        _ = prefixCard A N := rfl
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle_real :
        (N : ℝ) - ((Nat.factorial (2 * k) + M : ℕ) : ℝ) ≤ (prefixCard A N : ℝ) := by
      rcases le_or_gt (Nat.factorial (2 * k) + M) N with hle | hgt
      · have hnat : N - (Nat.factorial (2 * k) + M) ≤ prefixCard A N := by
          simpa [Nat.sub_sub, Nat.add_comm] using hcard_le
        have hcast : ((N - (Nat.factorial (2 * k) + M) : ℕ) : ℝ) ≤ (prefixCard A N : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hle] at hcast
      · have hneg : (N : ℝ) - ((Nat.factorial (2 * k) + M : ℕ) : ℝ) < 0 := by
          have hcast : (N : ℝ) < ((Nat.factorial (2 * k) + M : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
        exact hneg.le.trans (Nat.cast_nonneg _)
    rw [prefixCard_univ, div_self hNpos.ne', one_mul, ← div_self hNpos.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hle_real hNpos.le

private lemma witnessPair_isDistSeparated :
    IsDistSeparatedTuple (oneSidedShift (A := Bool)) ![witnessZero, witnessSeq] := by
  let x : Fin 2 → (ℕ → Bool) := ![witnessZero, witnessSeq]
  rw [isDistSeparatedTuple_iff_upperNaturalDensity le_rfl]
  refine ⟨1, zero_lt_one, ?_⟩
  have hseq :
      Filter.Tendsto (fun k : ℕ ↦ Nat.factorial (2 * k + 2)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K ↦
      ⟨K, fun k hk ↦ (by omega : K ≤ 2 * k + 2).trans (Nat.self_le_factorial _)⟩
  refine le_antisymm (upperNaturalDensity_le_one _) ?_
  refine le_upperNaturalDensity_of_tendsto_subseq_eventually
    (B := Set.univ) (seq := fun k : ℕ ↦ Nat.factorial (2 * k + 2)) (c := 1) (d := 1)
    (err := fun k : ℕ ↦
      (Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial (2 * k + 2) : ℝ))
    hseq ?_ ?_ ?_ |>.trans' (by norm_num)
  · refine tendsto_const_nhds.congr' ?_
    refine (Filter.eventually_ge_atTop 1).mono fun k _ ↦ ?_
    dsimp only
    have hpos : (0 : ℝ) < Nat.factorial (2 * k + 2) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [prefixCard_univ, div_self hpos.ne']
  · have hfac : ∀ k : ℕ,
        (Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial (2 * k + 2) : ℝ) =
          (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) := fun k ↦ by
      have hpos_f : (0 : ℝ) < Nat.factorial (2 * k + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac_eq : (Nat.factorial (2 * k + 2) : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * k + 1)
      rw [hfac_eq, mul_comm ((2 * k + 2 : ℕ) : ℝ), div_mul_eq_div_div, div_self hpos_f.ne']
    exact ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun k hk ↦ by omega⟩)).congr
        fun k ↦ (hfac k).symm
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    let N := Nat.factorial (2 * k + 2)
    let B : Set ℕ := {i : ℕ | 1 ≤ lowerDist le_rfl ((oneSidedShift (A := Bool))^[i] ∘ x)}
    have hsub : Set.Ico (Nat.factorial (2 * k + 1)) N ⊆ B ∩ Set.Iio N := by
      intro i ⟨hi1, hi2⟩
      refine ⟨le_lowerDist_iff.mpr fun j l hjl ↦ ?_, hi2⟩
      fin_cases j <;> fin_cases l
      · exact absurd hjl (by decide)
      · change 1 ≤ dist ((oneSidedShift (A := Bool))^[i] witnessZero)
            ((oneSidedShift (A := Bool))^[i] witnessSeq)
        have h0_ne : (oneSidedShift (A := Bool))^[i] witnessZero 0 ≠
            (oneSidedShift (A := Bool))^[i] witnessSeq 0 := by
          simp only [oneSidedShift_iterate_apply, zero_add, witnessZero]
          rw [witness_odd_eq_true (k := 2 * k + 1) ⟨k, rfl⟩ hi1 hi2]
          exact Bool.false_ne_true
        have hne_i : (oneSidedShift (A := Bool))^[i] witnessZero ≠
            (oneSidedShift (A := Bool))^[i] witnessSeq := fun h ↦ h0_ne (congrFun h 0)
        have hfd : PiNat.firstDiff ((oneSidedShift (A := Bool))^[i] witnessZero)
            ((oneSidedShift (A := Bool))^[i] witnessSeq) = 0 := by
          by_contra hpos
          exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
        rw [PiNat.dist_eq_of_ne hne_i, hfd, pow_zero]
      · exact absurd hjl (by decide)
      · exact absurd hjl (by decide)
    have hle_fac : Nat.factorial (2 * k + 1) ≤ N := Nat.factorial_le (by omega)
    have hcard_le : N - Nat.factorial (2 * k + 1) ≤ prefixCard B N := by
      calc N - Nat.factorial (2 * k + 1)
          = (Set.Ico (Nat.factorial (2 * k + 1)) N).ncard := by
            rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
        _ ≤ (B ∩ Set.Iio N).ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Iio N).subset Set.inter_subset_right)
        _ = prefixCard B N := rfl
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle_real : (N : ℝ) - (Nat.factorial (2 * k + 1) : ℝ) ≤ (prefixCard B N : ℝ) := by
      have hcast : ((N - Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤ (prefixCard B N : ℝ) := by
        exact_mod_cast hcard_le
      rwa [Nat.cast_sub hle_fac] at hcast
    rw [prefixCard_univ, div_self hNpos.ne', one_mul]
    conv_lhs => rw [← div_self hNpos.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hle_real hNpos.le

/-- Positive witness: `Dynamics.oneSidedShift (A := Bool)` (equipped with
`Dynamics.oneSidedShiftMetricSpace Bool`) admits an explicit distributionally $2$-scrambled pair.
-/
theorem exists_isDistScrambledSet_oneSidedShift_bool :
    ∃ S : Set (ℕ → Bool), S.ncard = 2 ∧
      @IsDistScrambledSet (ℕ → Bool) (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace
        (oneSidedShift (A := Bool)) 2 S := by
  let x : Fin 2 → (ℕ → Bool) := ![witnessZero, witnessSeq]
  have hne : witnessZero ≠ witnessSeq := by
    intro h
    have hval := congrFun h 1
    have h1 : witnessSeq 1 = true :=
      witness_odd_eq_true (k := 1) odd_one (by simp) (by norm_num)
    simp only [witnessZero] at hval
    rw [h1] at hval
    exact Bool.noConfusion hval
  have hx_inj : Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · rfl
  refine ⟨Set.range x, ?_, le_rfl, ?_⟩
  · rw [Set.ncard_range_of_injective hx_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro y hy hr
    have hy_perm : ∃ σ : Equiv.Perm (Fin 2), y = x ∘ σ := by
      have hy0_mem : y 0 ∈ Set.range x := hr ⟨0, rfl⟩
      have hy1_mem : y 1 ∈ Set.range x := hr ⟨1, rfl⟩
      obtain ⟨a, ha⟩ := hy0_mem
      obtain ⟨b, hb⟩ := hy1_mem
      have hab : a ≠ b := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (hy (ha.symm.trans (h ▸ hb)))
      let σ : Equiv.Perm (Fin 2) :=
        { toFun := fun i ↦ if i = 0 then a else b
          invFun := fun j ↦ if j = a then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
          right_inv := fun j ↦ by
            fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all }
      refine ⟨σ, funext fun i ↦ ?_⟩
      fin_cases i
      · exact ha.symm
      · exact hb.symm
    obtain ⟨σ, rfl⟩ := hy_perm
    rw [isDistScrambledTuple_comp_perm_iff]
    exact ⟨witnessPair_isDistProximal, witnessPair_isDistSeparated⟩

end OneSidedShiftWitness

end ScrambledWitnesses

end Dynamics
