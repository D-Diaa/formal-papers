/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential

/-!
# Bipartite Mixing Obstructions and Cofinite Homeomorphisms

This module formalizes period-2 (bipartite) obstructions to graph aperiodicity, graph topological
mixing, subshift topological mixing, and measure-theoretic weak mixing, strong mixing, and
Bernoullicity on one-sided topological Markov shifts (and systems measurably conjugate to them),
together with the induced homeomorphisms of cofinite topologies under arbitrary bijections. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Dynamics.IsGraphBipartite`: a two-coloring `c : V → Bool` reversed along every directed edge of
  `T : V → V → Prop`.
* `Dynamics.GraphReachableIn`: reachability in exactly `n` directed steps along `T`.
* `Dynamics.IsTopologicallyMixingGraph`: eventual reachability between every pair of vertices in
  all sufficiently large step counts.
* `Dynamics.IsGraphAperiodic`: eventual return to every vertex in all sufficiently large step
  counts.
* `Dynamics.cofiniteHomeomorphOfEquiv`: the homeomorphism between cofinite topologies induced by an
  equivalence `e : α ≃ β`.
* `Dynamics.boolSwapRel`: the toggle transition relation on `Bool`.

## Main results

* `Dynamics.IsGraphBipartite.not_self_edge`, `Dynamics.IsGraphBipartite.mono`,
  `Dynamics.IsGraphBipartite.restrict`: basic structural properties of bipartite transition
  relations.
* `Dynamics.IsGraphBipartite.color_of_graphReachableIn`: any `n`-step walk in a bipartite graph
  iterates `Bool.not` `n` times on the initial vertex color.
* `Dynamics.IsGraphBipartite.not_graphReachableIn_self_odd`: a bipartite graph has no closed walk
  of odd length.
* `Dynamics.IsGraphBipartite.not_isGraphAperiodic`,
  `Dynamics.IsGraphBipartite.not_isTopologicallyMixingGraph`: bipartite graphs on nonempty vertex
  sets are neither aperiodic nor topologically mixing.
* `Dynamics.IsGraphBipartite.not_subshift_topologicallyMixing`: one-sided Markov shifts over
  bipartite graphs with a nonempty cylinder fail topological mixing.
* `Dynamics.IsGraphBipartite.not_strongMixing_of_invariant`,
  `Dynamics.IsGraphBipartite.not_isWeaklyMixing`,
  `Dynamics.IsGraphBipartite.not_isStronglyMixing`,
  `Dynamics.IsGraphBipartite.not_isBernoulli`: probability measures on one-sided Markov shifts over
  bipartite graphs fail weak mixing, strong mixing, and Bernoullicity.
* `Dynamics.IsGraphBipartite.not_isWeaklyMixing_of_measurableEquiv`,
  `Dynamics.IsGraphBipartite.not_isStronglyMixing_of_measurableEquiv`: conjugacy transfer of the
  weak- and strong-mixing obstructions.

## References

* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, `doi:10.1017/9781108899727`.
* B. P. Kitchens, *Symbolic Dynamics: One-sided, Two-sided and Countable State Markov Shifts*,
  Springer, 1998, `doi:10.1007/978-3-642-58822-8`.
* P. Walters, *An Introduction to Ergodic Theory*, Springer, 1982, `doi:10.1007/978-1-4612-5775-2`.
* K. E. Petersen, *Ergodic Theory*, Cambridge University Press, 1983,
  `doi:10.1017/cbo9780511608728`.
-/

public section

namespace Dynamics

open MeasureTheory

universe u v

/-! ### 1. Bipartite Transition Relations and Directed Walks -/

/-- A directed transition relation `T : V → V → Prop` is bipartite with respect to
a two-coloring `c : V → Bool` if every directed edge reverses color. -/
def IsGraphBipartite {V : Type u} (T : V → V → Prop) (c : V → Bool) : Prop :=
  ∀ u v : V, T u v → c v = !(c u)

@[simp]
theorem isGraphBipartite_def {V : Type u} (T : V → V → Prop) (c : V → Bool) :
    IsGraphBipartite T c ↔ ∀ u v : V, T u v → c v = !(c u) :=
  Iff.rfl

/-- A bipartite transition relation has no self-loops. -/
theorem IsGraphBipartite.not_self_edge {V : Type u} {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) (a : V) : ¬ T a a := by
  intro haa
  have hc := hb a a haa
  cases hca : c a <;> simp [hca] at hc

/-- Bipartiteness is preserved when passing to a subrelation of directed edges. -/
theorem IsGraphBipartite.mono {V : Type u} {T T' : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) (hsub : ∀ u v : V, T' u v → T u v) :
    IsGraphBipartite T' c :=
  fun u v huv ↦ hb u v (hsub u v huv)

/-- Restricting a bipartite transition relation to a subtype preserves bipartiteness. -/
theorem IsGraphBipartite.restrict {V : Type u} {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) (P : V → Prop) :
    IsGraphBipartite (fun u v : {v : V // P v} ↦ T u.1 v.1) (fun v ↦ c v.1) :=
  fun u v huv ↦ hb u.1 v.1 huv

/-- `GraphReachableIn T n u v` holds when there is a directed walk of exact length
`n` from `u` to `v` along `T`. -/
def GraphReachableIn {V : Type u} (T : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w : V, T u w ∧ GraphReachableIn T n w v

@[simp]
theorem graphReachableIn_zero {V : Type u} (T : V → V → Prop) (u v : V) :
    GraphReachableIn T 0 u v ↔ u = v :=
  Iff.rfl

@[simp]
theorem graphReachableIn_succ {V : Type u} (T : V → V → Prop) (n : ℕ) (u v : V) :
    GraphReachableIn T (n + 1) u v ↔ ∃ w : V, T u w ∧ GraphReachableIn T n w v :=
  Iff.rfl

/-- A directed transition relation `T : V → V → Prop` is topologically mixing if for
every pair of vertices `a, b : V`, there is an `n`-step path from `a` to `b` for
all sufficiently large `n`. -/
def IsTopologicallyMixingGraph {V : Type u} (T : V → V → Prop) : Prop :=
  ∀ a b : V, ∃ N : ℕ, ∀ n ≥ N, GraphReachableIn T n a b

/-- Characterization of `IsTopologicallyMixingGraph`. -/
theorem isTopologicallyMixingGraph_def {V : Type u} (T : V → V → Prop) :
    IsTopologicallyMixingGraph T ↔ ∀ a b : V, ∃ N : ℕ, ∀ n ≥ N, GraphReachableIn T n a b :=
  Iff.rfl

/-- A directed transition relation `T : V → V → Prop` is aperiodic if every vertex
has closed walks of all sufficiently large lengths. -/
def IsGraphAperiodic {V : Type u} (T : V → V → Prop) : Prop :=
  ∀ a : V, ∃ N : ℕ, ∀ n ≥ N, GraphReachableIn T n a a

/-- Characterization of `IsGraphAperiodic`. -/
theorem isGraphAperiodic_def {V : Type u} (T : V → V → Prop) :
    IsGraphAperiodic T ↔ ∀ a : V, ∃ N : ℕ, ∀ n ≥ N, GraphReachableIn T n a a :=
  Iff.rfl

/-- Along any directed walk of length `n` in a bipartite graph, the endpoint color
is obtained by negating the starting color `n` times. -/
theorem IsGraphBipartite.color_of_graphReachableIn {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) {n : ℕ} {u v : V}
    (hr : GraphReachableIn T n u v) :
    c v = Nat.iterate Bool.not n (c u) := by
  induction n generalizing u with
  | zero =>
    rw [graphReachableIn_zero] at hr
    subst hr
    rfl
  | succ n ih =>
    rw [graphReachableIn_succ] at hr
    rcases hr with ⟨w, huw, hwv⟩
    rw [ih hwv, hb u w huw, Function.iterate_succ_apply]

private lemma iterate_not_odd (m : ℕ) (b : Bool) :
    Nat.iterate Bool.not (2 * m + 1) b = !b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Bool.not_not]

/-- A bipartite transition graph admits no closed directed walk of odd length. -/
theorem IsGraphBipartite.not_graphReachableIn_self_odd {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) (a : V) (k : ℕ) :
    ¬ GraphReachableIn T (2 * k + 1) a a := by
  intro hr
  have hc := hb.color_of_graphReachableIn hr
  rw [iterate_not_odd] at hc
  cases hca : c a <;> simp [hca] at hc

/-- A bipartite transition graph on a nonempty vertex set is not aperiodic. -/
theorem IsGraphBipartite.not_isGraphAperiodic {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) [Nonempty V] :
    ¬ IsGraphAperiodic T := by
  intro hap
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨N, hN⟩ := hap a
  exact hb.not_graphReachableIn_self_odd a N (hN (2 * N + 1) (by omega))

/-- A bipartite transition graph on a nonempty vertex set is not topologically mixing. -/
theorem IsGraphBipartite.not_isTopologicallyMixingGraph {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) [Nonempty V] :
    ¬ IsTopologicallyMixingGraph T := by
  intro hmix
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨N, hN⟩ := hmix a a
  exact hb.not_graphReachableIn_self_odd a N (hN (2 * N + 1) (by omega))

/-! ### 2. Obstructions on One-Sided Topological Markov Shifts -/

private lemma graphReachableIn_of_oneSidedMarkov {V : Type u} {T : V → V → Prop}
    (y : OneSidedMarkovSpace T) (m n : ℕ) :
    GraphReachableIn T n (y.1 m) (y.1 (m + n)) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.add_zero, graphReachableIn_zero]
  | succ n ih =>
    rw [graphReachableIn_succ]
    refine ⟨y.1 (m + 1), y.2 m, ?_⟩
    have hadd : m + (n + 1) = (m + 1) + n := by omega
    rw [hadd]
    exact ih (m + 1)

/-- If the underlying transition graph is bipartite and some symbol `a` initiates at least
one admissible sequence, then the one-sided Markov shift is not topologically mixing. -/
theorem IsGraphBipartite.not_subshift_topologicallyMixing {V : Type u}
    [TopologicalSpace V] [DiscreteTopology V] {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) {a : V}
    (ha : Nonempty {x : OneSidedMarkovSpace T // x.1 0 = a}) :
    ¬ (∀ U V' : Set (OneSidedMarkovSpace T),
      IsOpen U → U.Nonempty → IsOpen V' → V'.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ((oneSidedMarkovShift T)^[n] ⁻¹' U ∩ V').Nonempty) := by
  intro hmix
  let U : Set (OneSidedMarkovSpace T) := {x | x.1 0 = a}
  have hcont0 : Continuous (fun x : OneSidedMarkovSpace T ↦ x.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hUopen : IsOpen U := (isOpen_discrete {a}).preimage hcont0
  have hUne : U.Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := ha
    exact ⟨x, hx⟩
  obtain ⟨N, hN⟩ := hmix U U hUopen hUne hUopen hUne
  obtain ⟨y, hy1, hy2⟩ := hN (2 * N + 1) (by omega)
  change ((oneSidedMarkovShift T)^[2 * N + 1] y).1 0 = a at hy1
  change y.1 0 = a at hy2
  rw [oneSidedMarkovShift_iterate_val_apply] at hy1
  have hr : GraphReachableIn T (2 * N + 1) a a := by
    have hwalk := graphReachableIn_of_oneSidedMarkov y 0 (2 * N + 1)
    rwa [hy2, hy1] at hwalk
  exact hb.not_graphReachableIn_self_odd a N hr

private lemma preimage_oneSidedMarkovShift_color {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) (b : Bool) :
    (oneSidedMarkovShift T) ⁻¹' {x : OneSidedMarkovSpace T | c (x.1 0) = b} =
      {x : OneSidedMarkovSpace T | c (x.1 0) = !b} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, oneSidedMarkovShift_val_apply]
  rw [hb (x.1 0) (x.1 1) (x.2 0)]
  cases c (x.1 0) <;> cases b <;> simp

private lemma preimage_iterate_odd_color_false {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) (k : ℕ) :
    (oneSidedMarkovShift T)^[2 * k + 1] ⁻¹'
        {x : OneSidedMarkovSpace T | c (x.1 0) = false} =
      {x : OneSidedMarkovSpace T | c (x.1 0) = true} := by
  induction k with
  | zero =>
    simpa using preimage_oneSidedMarkovShift_color hb false
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, Function.iterate_succ', Function.iterate_succ',
      Set.preimage_comp, Set.preimage_comp,
      preimage_oneSidedMarkovShift_color hb false, Bool.not_false,
      preimage_oneSidedMarkovShift_color hb true, Bool.not_true, ih]

private lemma preimage_iterate_even_color_false {V : Type u} {T : V → V → Prop}
    {c : V → Bool} (hb : IsGraphBipartite T c) (k : ℕ) :
    (oneSidedMarkovShift T)^[2 * k] ⁻¹'
        {x : OneSidedMarkovSpace T | c (x.1 0) = false} =
      {x : OneSidedMarkovSpace T | c (x.1 0) = false} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, Function.iterate_succ', Function.iterate_succ',
      Set.preimage_comp, Set.preimage_comp,
      preimage_oneSidedMarkovShift_color hb false, Bool.not_false,
      preimage_oneSidedMarkovShift_color hb true, Bool.not_true, ih]

private lemma measurableSet_color_false {V : Type u}
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (T : V → V → Prop) (c : V → Bool) :
    MeasurableSet {x : OneSidedMarkovSpace T | c (x.1 0) = false} :=
  (Measurable.of_discrete.comp (measurable_val_apply_oneSided T 0))
    (measurableSet_singleton false)

private lemma disjoint_color_false_true {V : Type u} (T : V → V → Prop) (c : V → Bool) :
    Disjoint {x : OneSidedMarkovSpace T | c (x.1 0) = false}
      {x : OneSidedMarkovSpace T | c (x.1 0) = true} := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  change c (x.1 0) = false at hxA
  change c (x.1 0) = true at hxB
  rw [hxA] at hxB
  exact Bool.false_ne_true hxB

private lemma preimage_iterate_odd_color_false_inter_empty {V : Type u}
    {T : V → V → Prop} {c : V → Bool} (hb : IsGraphBipartite T c) (k : ℕ) :
    (oneSidedMarkovShift T)^[2 * k + 1] ⁻¹'
        {x : OneSidedMarkovSpace T | c (x.1 0) = false} ∩
      {x : OneSidedMarkovSpace T | c (x.1 0) = false} = ∅ := by
  rw [preimage_iterate_odd_color_false hb k]
  exact (disjoint_color_false_true T c).symm.inter_eq

private lemma measure_color_false_toReal {V : Type u}
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ]
    (hinv : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    (μ {x : OneSidedMarkovSpace T | c (x.1 0) = false}).toReal = 1 / 2 := by
  let A : Set (OneSidedMarkovSpace T) := {x | c (x.1 0) = false}
  let B : Set (OneSidedMarkovSpace T) := {x | c (x.1 0) = true}
  have hmeas0 : Measurable (fun x : OneSidedMarkovSpace T ↦ c (x.1 0)) :=
    Measurable.of_discrete.comp (measurable_val_apply_oneSided T 0)
  have hAmeas : MeasurableSet A := hmeas0 (measurableSet_singleton false)
  have hBmeas : MeasurableSet B := hmeas0 (measurableSet_singleton true)
  have hpreA : (oneSidedMarkovShift T) ⁻¹' A = B :=
    preimage_oneSidedMarkovShift_color hb false
  have hdisj : Disjoint A B := disjoint_color_false_true T c
  have hunion : A ∪ B = Set.univ := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases c (x.1 0) <;> simp
  have hμB : μ B = μ A := by
    rw [← hpreA]
    exact hinv.measure_preimage hAmeas.nullMeasurableSet
  have hμA_add : μ A + μ A = 1 := by
    calc
      μ A + μ A = μ A + μ B := by rw [hμB]
      _ = μ (A ∪ B) := (measure_union hdisj hBmeas).symm
      _ = μ Set.univ := by rw [hunion]
      _ = 1 := measure_univ
  have hne : μ A ≠ ⊤ := measure_ne_top μ A
  have hsum : (μ A + μ A).toReal = (1 : ENNReal).toReal := congrArg ENNReal.toReal hμA_add
  rw [ENNReal.toReal_add hne hne, ENNReal.toReal_one] at hsum
  linarith

/-- No shift-invariant probability measure on a one-sided Markov shift over a
bipartite transition graph is strongly mixing. -/
theorem IsGraphBipartite.not_strongMixing_of_invariant {V : Type u}
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ]
    (hinv : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    ∃ A : Set (OneSidedMarkovSpace T), MeasurableSet A ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦
          (μ ((oneSidedMarkovShift T)^[n] ⁻¹' A ∩ A)).toReal -
            (μ A).toReal * (μ A).toReal)
        Filter.atTop (nhds 0) := by
  let A : Set (OneSidedMarkovSpace T) := {x | c (x.1 0) = false}
  have hAmeas : MeasurableSet A := measurableSet_color_false T c
  have hμA_real : (μ A).toReal = 1 / 2 := measure_color_false_toReal hb hinv
  refine ⟨A, hAmeas, fun htend ↦ ?_⟩
  have hodd_tend : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hsub : Filter.Tendsto
      (fun k : ℕ ↦
        (μ ((oneSidedMarkovShift T)^[2 * k + 1] ⁻¹' A ∩ A)).toReal -
          (μ A).toReal * (μ A).toReal)
      Filter.atTop (nhds 0) :=
    htend.comp hodd_tend
  have hconst : (fun k : ℕ ↦
      (μ ((oneSidedMarkovShift T)^[2 * k + 1] ⁻¹' A ∩ A)).toReal -
        (μ A).toReal * (μ A).toReal) = fun _ : ℕ ↦ (-1 / 4 : ℝ) := by
    ext k
    rw [preimage_iterate_odd_color_false_inter_empty hb k, measure_empty, ENNReal.toReal_zero,
      hμA_real]
    norm_num
  rw [hconst] at hsub
  have hzero : (-1 / 4 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsub
  norm_num at hzero

/-- No probability measure on a one-sided Markov shift over a bipartite transition graph
is weakly mixing. -/
theorem IsGraphBipartite.not_isWeaklyMixing {V : Type u}
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] :
    ¬ MeasureTheory.IsWeaklyMixing (oneSidedMarkovShift T) μ := by
  intro hwm
  rcases (MeasureTheory.isWeaklyMixing_prob_iff (T := oneSidedMarkovShift T)
    (μ := μ)).mp hwm with ⟨hinv, hmix⟩
  let A : Set (OneSidedMarkovSpace T) := {x | c (x.1 0) = false}
  have hAmeas : MeasurableSet A := measurableSet_color_false T c
  have hμA_real : μ.real A = 1 / 2 := by
    rw [Measure.real_def]
    exact measure_color_false_toReal hb hinv
  have htend := hmix hAmeas hAmeas
  have hterm : ∀ k : ℕ,
      |μ.real ((oneSidedMarkovShift T)^[k] ⁻¹' A ∩ A) - μ.real A * μ.real A| = 1 / 4 := by
    intro k
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [preimage_iterate_even_color_false hb m, Set.inter_self, hμA_real]
      norm_num
    · rw [preimage_iterate_odd_color_false_inter_empty hb m, measureReal_empty, hμA_real]
      norm_num
  have hev :
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          |μ.real ((oneSidedMarkovShift T)^[k] ⁻¹' A ∩ A) - μ.real A * μ.real A|)
        =ᶠ[Filter.atTop] fun _ : ℕ ↦ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn0]
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    htend.congr' hev
  have hzero : (1 / 4 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at hzero

/-- No probability measure on a one-sided Markov shift over a bipartite transition graph
is strongly mixing. -/
theorem IsGraphBipartite.not_isStronglyMixing {V : Type u}
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] :
    ¬ MeasureTheory.IsStronglyMixing (oneSidedMarkovShift T) μ :=
  fun hsm ↦ hb.not_isWeaklyMixing hsm.isWeaklyMixing

/-- No probability measure on a standard Borel one-sided Markov shift over a bipartite
transition graph is Bernoulli. -/
theorem IsGraphBipartite.not_isBernoulli {V : Type u}
    [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : V → V → Prop} {c : V → Bool}
    (hb : IsGraphBipartite T c) [StandardBorelSpace (OneSidedMarkovSpace T)]
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ] :
    ¬ MeasureTheory.IsBernoulli (oneSidedMarkovShift T) μ :=
  fun hB ↦ hb.not_isStronglyMixing hB.isStronglyMixing

/-- Any measure-preserving system measurably conjugate to a one-sided Markov shift over a
bipartite transition graph fails weak mixing. -/
theorem IsGraphBipartite.not_isWeaklyMixing_of_measurableEquiv {X : Type v}
    [MeasurableSpace X] {V : Type u} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {T : V → V → Prop} {c : V → Bool} (hb : IsGraphBipartite T c)
    {f : X → X} {ν : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure (OneSidedMarkovSpace T)}
    (e : X ≃ᵐ OneSidedMarkovSpace T) (he : MeasurePreserving e ν μ)
    (hconj : e ∘ f = oneSidedMarkovShift T ∘ e) :
    ¬ MeasureTheory.IsWeaklyMixing f ν := by
  intro hwm
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [← he.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    simp⟩
  have hsem : Function.Semiconj e f (oneSidedMarkovShift T) := fun x ↦ congrFun hconj x
  exact hb.not_isWeaklyMixing
    (he.isWeaklyMixing_of_semiconj hwm (measurable_oneSidedMarkovShift T) hsem)

/-- Any measure-preserving system measurably conjugate to a one-sided Markov shift over a
bipartite transition graph fails strong mixing. -/
theorem IsGraphBipartite.not_isStronglyMixing_of_measurableEquiv {X : Type v}
    [MeasurableSpace X] {V : Type u} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {T : V → V → Prop} {c : V → Bool} (hb : IsGraphBipartite T c)
    {f : X → X} {ν : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure (OneSidedMarkovSpace T)}
    (e : X ≃ᵐ OneSidedMarkovSpace T) (he : MeasurePreserving e ν μ)
    (hconj : e ∘ f = oneSidedMarkovShift T ∘ e) :
    ¬ MeasureTheory.IsStronglyMixing f ν :=
  fun hsm ↦ hb.not_isWeaklyMixing_of_measurableEquiv e he hconj hsm.isWeaklyMixing

/-! ### 3. Homeomorphisms of Cofinite Topologies and Concrete Witnesses -/

/-- Any bijection `e : α ≃ β` induces a homeomorphism between `CofiniteTopology α`
and `CofiniteTopology β`. -/
@[expose]
def cofiniteHomeomorphOfEquiv {α : Type u} {β : Type v} (e : α ≃ β) :
    CofiniteTopology α ≃ₜ CofiniteTopology β where
  toEquiv :=
    (CofiniteTopology.of (X := α)).symm.trans (e.trans (CofiniteTopology.of (X := β)))
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    rcases CofiniteTopology.isClosed_iff.mp hs with rfl | hfin
    · exact CofiniteTopology.isClosed_iff.mpr (Or.inl Set.preimage_univ)
    · exact CofiniteTopology.isClosed_iff.mpr (Or.inr (hfin.preimage (Equiv.injective _).injOn))
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    rcases CofiniteTopology.isClosed_iff.mp hs with rfl | hfin
    · exact CofiniteTopology.isClosed_iff.mpr (Or.inl Set.preimage_univ)
    · exact CofiniteTopology.isClosed_iff.mpr
        (Or.inr (hfin.preimage
          ((CofiniteTopology.of (X := α)).symm.trans
            (e.trans (CofiniteTopology.of (X := β)))).symm.injective.injOn))

@[simp]
theorem cofiniteHomeomorphOfEquiv_apply {α : Type u} {β : Type v} (e : α ≃ β)
    (x : CofiniteTopology α) :
    cofiniteHomeomorphOfEquiv e x = CofiniteTopology.of (e (CofiniteTopology.of.symm x)) :=
  rfl

@[simp]
theorem cofiniteHomeomorphOfEquiv_symm_apply {α : Type u} {β : Type v} (e : α ≃ β)
    (y : CofiniteTopology β) :
    (cofiniteHomeomorphOfEquiv e).symm y =
      CofiniteTopology.of (e.symm (CofiniteTopology.of.symm y)) :=
  rfl

/-- Applying `cofiniteHomeomorphOfEquiv e` to `CofiniteTopology.of a` yields
`CofiniteTopology.of (e a)`. -/
theorem cofiniteHomeomorphOfEquiv_of {α : Type u} {β : Type v} (e : α ≃ β) (a : α) :
    cofiniteHomeomorphOfEquiv e (CofiniteTopology.of a) = CofiniteTopology.of (e a) :=
  rfl

/-- Applying `(cofiniteHomeomorphOfEquiv e).symm` to `CofiniteTopology.of b` yields
`CofiniteTopology.of (e.symm b)`. -/
theorem cofiniteHomeomorphOfEquiv_symm_of {α : Type u} {β : Type v} (e : α ≃ β) (b : β) :
    (cofiniteHomeomorphOfEquiv e).symm (CofiniteTopology.of b) = CofiniteTopology.of (e.symm b) :=
  rfl

/-- The toggle transition relation on `Bool`, allowing transitions `a ↦ !a`. -/
def boolSwapRel (a b : Bool) : Prop :=
  b = !a

@[simp]
theorem boolSwapRel_iff (a b : Bool) : boolSwapRel a b ↔ b = !a :=
  Iff.rfl

/-- The toggle relation `boolSwapRel` on `Bool` is bipartite with respect to `id`. -/
theorem isGraphBipartite_boolSwapRel : IsGraphBipartite boolSwapRel id := by
  intro u v huv
  exact huv

/-- `SwapRel` on `Fin 2` is bipartite with respect to the indicator of `1`. -/
theorem isGraphBipartite_swapRel :
    IsGraphBipartite SwapRel (fun i : Fin 2 ↦ decide (i = 1)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [swapRel_iff] at hij ⊢

/-- The full transition relation on `Fin 2` is not bipartite for any two-coloring. -/
theorem not_isGraphBipartite_fullRel_fin2 (c : Fin 2 → Bool) :
    ¬ IsGraphBipartite (FullRel (Fin 2)) c := by
  intro hb
  have h0 := hb 0 0 trivial
  cases hc : c 0 <;> simp [hc] at h0

end Dynamics
