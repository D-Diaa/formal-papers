/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MatchingCovered
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Weighted Graph Dimer Models, Gauge Invariance, and Pendant Removal

This module develops the foundations of finite weighted dimer models (perfect matching models) on
simple graphs using standard Lean axioms:

* **Perfect matching carrier**: `SimpleGraph.PerfectMatching` wrapping a finite edge set
  `Finset (Sym2 V)` satisfying `SimpleGraph.IsPerfectMatchingSet`, with `DecidableEq`, `Fintype`,
  `MeasurableSpace`, `DiscreteMeasurableSpace`, degree-counting identity `2 * |M| = |V|`, and
  graph isomorphism transport `SimpleGraph.PerfectMatching.isoEquiv`.
* **Dimer partition function and Gibbs measure**: `ProbabilityTheory.dimerWeight`,
  `ProbabilityTheory.dimerPartitionFn`, `ProbabilityTheory.dimerProb`,
  `ProbabilityTheory.dimerMeasure`, probability-measure certification, and expectation formula.
* **Gauge transformation invariance**: single-vertex gauge `ProbabilityTheory.vertexGaugeWeight`
  and multi-vertex gauge `ProbabilityTheory.gaugeWeight`, proving multiplicative scaling of
  weights and partition functions and exact invariance of dimer probabilities and measures.
* **Pendant edge (forced edge) removal**: explicit bijection
  `ProbabilityTheory.pendantRemovalEquiv` and partition function factorization
  `ProbabilityTheory.dimerPartitionFn_pendantRemoval` when a vertex has degree one.
* **Concrete witness**: exact evaluation `ProbabilityTheory.dimerPartitionFn_cycleGraph_four`
  on the 4-cycle `C₄`.

## Main declarations

* `SimpleGraph.PerfectMatching`, `SimpleGraph.PerfectMatching.ext`,
  `SimpleGraph.PerfectMatching.mem_edgeSet`, `SimpleGraph.PerfectMatching.existsUnique_edge_mem`,
  `SimpleGraph.PerfectMatching.existsUnique_partner`,
  `SimpleGraph.PerfectMatching.card_edges_mul_two`, `SimpleGraph.PerfectMatching.isoEquiv`.
* `ProbabilityTheory.dimerWeight`, `ProbabilityTheory.dimerPartitionFn`,
  `ProbabilityTheory.dimerProb`, `ProbabilityTheory.dimerMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_dimerMeasure`, `ProbabilityTheory.dimerExpect`.
* `ProbabilityTheory.vertexGaugeWeight`, `ProbabilityTheory.dimerWeight_vertexGaugeWeight`,
  `ProbabilityTheory.dimerPartitionFn_vertexGaugeWeight`,
  `ProbabilityTheory.dimerProb_vertexGaugeWeight`,
  `ProbabilityTheory.dimerMeasure_vertexGaugeWeight`.
* `ProbabilityTheory.gaugeWeight`, `ProbabilityTheory.dimerWeight_gaugeWeight`,
  `ProbabilityTheory.dimerPartitionFn_gaugeWeight`, `ProbabilityTheory.dimerProb_gaugeWeight`,
  `ProbabilityTheory.dimerMeasure_gaugeWeight`.
* `ProbabilityTheory.mem_edges_of_pendant`, `ProbabilityTheory.pendantRemovalEquiv`,
  `ProbabilityTheory.dimerWeight_pendantRemovalEquiv`,
  `ProbabilityTheory.dimerPartitionFn_pendantRemoval`.
* `ProbabilityTheory.dimerPartitionFn_cycleGraph_four`.
-/

public section

open scoped BigOperators
open MeasureTheory

universe u v

namespace SimpleGraph

section PerfectMatching

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A finite perfect matching of a simple graph `G`, represented by its finite edge set
`edges : Finset (Sym2 V)` satisfying `SimpleGraph.IsPerfectMatchingSet`. -/
@[ext]
structure PerfectMatching (G : SimpleGraph V) where
  /-- The finite set of edges in the perfect matching. -/
  edges : Finset (Sym2 V)
  /-- Proof that `edges` is a perfect matching set of `G`. -/
  isPerfectMatching : G.IsPerfectMatchingSet (edges : Set (Sym2 V))

namespace PerfectMatching

/-- The coercion from `G.PerfectMatching` to `Finset (Sym2 V)` is injective. -/
theorem edges_injective : Function.Injective (PerfectMatching.edges (G := G)) :=
  fun _ _ h ↦ PerfectMatching.ext h

instance instDecidableEq [DecidableEq V] : DecidableEq G.PerfectMatching :=
  edges_injective.decidableEq

noncomputable instance instFintype [Fintype V] : Fintype G.PerfectMatching := by
  classical
  exact Fintype.ofEquiv {s : Finset (Sym2 V) // G.IsPerfectMatchingSet (s : Set (Sym2 V))}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun M ↦ ⟨M.edges, M.isPerfectMatching⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instMeasurableSpace : MeasurableSpace G.PerfectMatching := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace G.PerfectMatching :=
  ⟨fun _ ↦ trivial⟩

/-- Every edge of a perfect matching belongs to the edge set of `G`. -/
theorem mem_edgeSet (M : G.PerfectMatching) {e : Sym2 V} (he : e ∈ M.edges) : e ∈ G.edgeSet :=
  M.isPerfectMatching.isMatchingSet.1 he

/-- Endpoints of an edge in a perfect matching are adjacent in `G`. -/
theorem adj_of_mem (M : G.PerfectMatching) {u w : V} (h : s(u, w) ∈ M.edges) : G.Adj u w :=
  G.mem_edgeSet.mp (M.mem_edgeSet h)

/-- Endpoints of an edge in a perfect matching are distinct. -/
theorem ne_of_mem (M : G.PerfectMatching) {u w : V} (h : s(u, w) ∈ M.edges) : u ≠ w :=
  (M.adj_of_mem h).ne

/-- No edge in a perfect matching is a diagonal (self-loop). -/
theorem not_isDiag_of_mem (M : G.PerfectMatching) {e : Sym2 V} (he : e ∈ M.edges) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (M.mem_edgeSet he)

/-- Two edges in a perfect matching sharing a vertex must coincide. -/
theorem eq_of_mem_of_mem (M : G.PerfectMatching) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ M.edges) (he₂ : e₂ ∈ M.edges) {x : V} (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) :
    e₁ = e₂ :=
  M.isPerfectMatching.isMatchingSet.eq_of_mem_of_mem he₁ he₂ hx₁ hx₂

/-- Every vertex lies on a unique edge of a perfect matching. -/
theorem existsUnique_edge_mem (M : G.PerfectMatching) (x : V) :
    ∃! e, e ∈ M.edges ∧ x ∈ e :=
  M.isPerfectMatching.isMatchingSet.existsUnique_of_mem
    ((SimpleGraph.isPerfectMatchingSet_iff.mp M.isPerfectMatching).2 x)

/-- Every vertex has a unique matched partner in a perfect matching. -/
theorem existsUnique_partner (M : G.PerfectMatching) (x : V) :
    ∃! y : V, s(x, y) ∈ M.edges := by
  obtain ⟨e, ⟨heM, hxe⟩, huniq⟩ := M.existsUnique_edge_mem x
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
  refine ⟨y, heM, fun z hz ↦ ?_⟩
  have hz' : s(x, z) ∈ M.edges := hz
  have hEq : s(x, z) = s(x, y) := huniq s(x, z) ⟨hz', Sym2.mem_mk_left x z⟩
  rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨hxy, _⟩
  · rfl
  · exact absurd hxy (M.ne_of_mem heM)

private lemma biUnion_toFinset_eq_univ [Fintype V] [DecidableEq V] (M : G.PerfectMatching) :
    M.edges.biUnion Sym2.toFinset = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Sym2.mem_toFinset, Finset.mem_univ, iff_true]
  obtain ⟨e, heM, hxe⟩ := (SimpleGraph.isPerfectMatchingSet_iff.mp M.isPerfectMatching).2 x
  exact ⟨e, heM, hxe⟩

private lemma pairwiseDisjoint_toFinset [DecidableEq V] (M : G.PerfectMatching) :
    (M.edges : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
  intro e₁ he₁ e₂ he₂ hne
  change Disjoint e₁.toFinset e₂.toFinset
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne (M.eq_of_mem_of_mem he₁ he₂ (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂))

/-- Twice the number of edges in a perfect matching equals the number of vertices. -/
theorem card_edges_mul_two [Fintype V] (M : G.PerfectMatching) :
    2 * M.edges.card = Fintype.card V := by
  classical
  have hbi : (M.edges.biUnion Sym2.toFinset).card = Fintype.card V := by
    rw [M.biUnion_toFinset_eq_univ, Finset.card_univ]
  rw [Finset.card_biUnion M.pairwiseDisjoint_toFinset] at hbi
  have hsum : ∑ e ∈ M.edges, e.toFinset.card = ∑ _e ∈ M.edges, 2 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := M.ne_of_mem he
      rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm] at hbi
  exact hbi

/-- A graph isomorphism induces an equivalence between perfect matchings. -/
def isoEquiv (φ : G ≃g H) : G.PerfectMatching ≃ H.PerfectMatching where
  toFun M :=
    { edges := M.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
      isPerfectMatching := by
        rw [Finset.coe_map]
        exact (φ.isPerfectMatchingSet_image_iff (M.edges : Set (Sym2 V))).mpr M.isPerfectMatching }
  invFun M :=
    { edges := M.edges.map ⟨Sym2.map φ.symm, Sym2.map.injective φ.symm.injective⟩
      isPerfectMatching := by
        rw [Finset.coe_map]
        exact (φ.symm.isPerfectMatchingSet_image_iff (M.edges : Set (Sym2 W))).mpr
          M.isPerfectMatching }
  left_inv M := by
    ext e
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨f, ⟨g, hg, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hg
    · intro he
      refine ⟨Sym2.map φ e, ⟨e, he, rfl⟩, ?_⟩
      simp [Sym2.map_map]
  right_inv M := by
    ext e
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨f, ⟨g, hg, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hg
    · intro he
      refine ⟨Sym2.map φ.symm e, ⟨e, he, rfl⟩, ?_⟩
      simp [Sym2.map_map]

/-- Unfolding characterization of `SimpleGraph.PerfectMatching.isoEquiv` on edge sets. -/
@[simp]
theorem edges_isoEquiv (φ : G ≃g H) (M : G.PerfectMatching) :
    (isoEquiv φ M).edges = M.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ := by
  rfl

/-- Inverse of `SimpleGraph.PerfectMatching.isoEquiv` equals `isoEquiv` of the inverse. -/
@[simp]
theorem isoEquiv_symm (φ : G ≃g H) : (isoEquiv φ).symm = isoEquiv φ.symm := by
  rfl

/-- Membership characterization for edges of `SimpleGraph.PerfectMatching.isoEquiv`. -/
theorem mem_edges_isoEquiv_iff (φ : G ≃g H) (M : G.PerfectMatching) (e : Sym2 W) :
    e ∈ (isoEquiv φ M).edges ↔ ∃ f ∈ M.edges, Sym2.map φ f = e := by
  simp [edges_isoEquiv]

end PerfectMatching

end PerfectMatching

end SimpleGraph

namespace ProbabilityTheory

section DimerMeasure

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The dimer weight of a finite edge set `M` with respect to edge weights `w : Sym2 V → ℝ`,
given by the product `∏ e ∈ M, w e`. -/
def dimerWeight (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : ℝ :=
  ∏ e ∈ M, w e

/-- Unfolding formula for `ProbabilityTheory.dimerWeight`. -/
theorem dimerWeight_def (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) :
    dimerWeight w M = ∏ e ∈ M, w e := by
  rfl

/-- The dimer weight of the empty edge set is `1`. -/
@[simp]
theorem dimerWeight_empty (w : Sym2 V → ℝ) : dimerWeight w ∅ = 1 := by
  rw [dimerWeight_def, Finset.prod_empty]

/-- Inserting a fresh edge multiplies the dimer weight by that edge's weight. -/
@[simp]
theorem dimerWeight_insert [DecidableEq V] (w : Sym2 V → ℝ) {e : Sym2 V} {M : Finset (Sym2 V)}
    (he : e ∉ M) : dimerWeight w (insert e M) = w e * dimerWeight w M := by
  rw [dimerWeight_def, dimerWeight_def, Finset.prod_insert he]

/-- Nonnegativity of `ProbabilityTheory.dimerWeight` under nonnegative edge weights on `M`. -/
theorem dimerWeight_nonneg {w : Sym2 V → ℝ} {M : Finset (Sym2 V)}
    (hw : ∀ e ∈ M, 0 ≤ w e) : 0 ≤ dimerWeight w M :=
  Finset.prod_nonneg hw

/-- Strict positivity of `ProbabilityTheory.dimerWeight` under strictly positive weights on `M`. -/
theorem dimerWeight_pos {w : Sym2 V → ℝ} {M : Finset (Sym2 V)}
    (hw : ∀ e ∈ M, 0 < w e) : 0 < dimerWeight w M :=
  Finset.prod_pos hw

/-- Congruence of `ProbabilityTheory.dimerWeight` for weight functions agreeing on `M`. -/
theorem dimerWeight_congr {w₁ w₂ : Sym2 V → ℝ} {M : Finset (Sym2 V)}
    (h : ∀ e ∈ M, w₁ e = w₂ e) : dimerWeight w₁ M = dimerWeight w₂ M :=
  Finset.prod_congr rfl h

/-- The dimer partition function of a finite weighted graph `(G, w)`, defined as the sum of dimer
weights over all perfect matchings of `G`. -/
noncomputable def dimerPartitionFn [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ M : G.PerfectMatching, dimerWeight w M.edges

/-- Unfolding formula for `ProbabilityTheory.dimerPartitionFn`. -/
theorem dimerPartitionFn_def [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    dimerPartitionFn G w = ∑ M : G.PerfectMatching, dimerWeight w M.edges := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.dimerPartitionFn` under nonnegative edge weights. -/
theorem dimerPartitionFn_nonneg [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    0 ≤ dimerPartitionFn G w :=
  Finset.sum_nonneg fun M _ ↦ dimerWeight_nonneg fun e he ↦ hw e (M.mem_edgeSet he)

/-- Strict positivity of `ProbabilityTheory.dimerPartitionFn` when `G` admits a perfect matching
and all edge weights are strictly positive. -/
theorem dimerPartitionFn_pos_of_pos [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} [Nonempty G.PerfectMatching]
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    0 < dimerPartitionFn G w :=
  Finset.sum_pos (fun M _ ↦ dimerWeight_pos fun e he ↦ hw e (M.mem_edgeSet he)) Finset.univ_nonempty

/-- Invariance of `ProbabilityTheory.dimerPartitionFn` under graph isomorphisms. -/
theorem dimerPartitionFn_iso [Fintype V] [Fintype W]
    (φ : G ≃g H) (w : Sym2 W → ℝ) :
    dimerPartitionFn H w = dimerPartitionFn G (fun e ↦ w (Sym2.map φ e)) := by
  rw [dimerPartitionFn_def, dimerPartitionFn_def]
  refine Fintype.sum_equiv (SimpleGraph.PerfectMatching.isoEquiv φ).symm _ _ fun M ↦ ?_
  rw [dimerWeight_def, dimerWeight_def, SimpleGraph.PerfectMatching.isoEquiv_symm,
    SimpleGraph.PerfectMatching.edges_isoEquiv, Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp [Sym2.map_map]

/-- The Boltzmann dimer probability of a perfect matching `M` of `(G, w)`. -/
noncomputable def dimerProb [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (M : G.PerfectMatching) : ℝ :=
  dimerWeight w M.edges / dimerPartitionFn G w

/-- Unfolding formula for `ProbabilityTheory.dimerProb`. -/
theorem dimerProb_def [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (M : G.PerfectMatching) :
    dimerProb G w M = dimerWeight w M.edges / dimerPartitionFn G w := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.dimerProb` under nonnegative edge weights. -/
theorem dimerProb_nonneg [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (M : G.PerfectMatching) :
    0 ≤ dimerProb G w M :=
  div_nonneg (dimerWeight_nonneg fun e he ↦ hw e (M.mem_edgeSet he))
    (dimerPartitionFn_nonneg hw)

/-- The dimer probabilities sum to `1` whenever the partition function is nonzero. -/
theorem sum_dimerProb_eq_one [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hZ : dimerPartitionFn G w ≠ 0) :
    ∑ M : G.PerfectMatching, dimerProb G w M = 1 := by
  simp_rw [dimerProb_def, ← Finset.sum_div, ← dimerPartitionFn_def, div_self hZ]

/-- The Boltzmann dimer probability measure on `G.PerfectMatching`. -/
noncomputable def dimerMeasure [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) : Measure G.PerfectMatching :=
  Measure.sum fun M ↦ ENNReal.ofReal (dimerProb G w M) • Measure.dirac M

/-- Unfolding formula for `ProbabilityTheory.dimerMeasure`. -/
theorem dimerMeasure_def [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    dimerMeasure G w = Measure.sum fun M ↦ ENNReal.ofReal (dimerProb G w M) • Measure.dirac M := by
  rfl

/-- Singleton mass of `ProbabilityTheory.dimerMeasure`. -/
@[simp]
theorem dimerMeasure_singleton [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (M : G.PerfectMatching) :
    dimerMeasure G w {M} = ENNReal.ofReal (dimerProb G w M) := by
  rw [dimerMeasure_def, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  rw [tsum_eq_single M]
  · simp
  · intro N hN
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hN)]

/-- Real-valued singleton mass of `ProbabilityTheory.dimerMeasure` under nonnegative weights. -/
theorem dimerMeasure_real_singleton [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (M : G.PerfectMatching) :
    (dimerMeasure G w).real {M} = dimerProb G w M := by
  rw [Measure.real, dimerMeasure_singleton, ENNReal.toReal_ofReal (dimerProb_nonneg hw M)]

/-- `ProbabilityTheory.dimerMeasure` is a probability measure when edge weights are nonnegative
and the partition function is strictly positive. -/
theorem isProbabilityMeasure_dimerMeasure [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hZ : 0 < dimerPartitionFn G w) :
    IsProbabilityMeasure (dimerMeasure G w) := by
  refine ⟨?_⟩
  rw [dimerMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun M _ ↦ dimerProb_nonneg hw M),
    sum_dimerProb_eq_one hZ.ne', ENNReal.ofReal_one]

private lemma integral_finset_sum_smul_dirac {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (s : Finset α) (c : α → ℝ) (f : α → ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, ENNReal.ofReal (c a) • Measure.dirac a) =
      ∑ a ∈ s, (ENNReal.ofReal (c a)).toReal * f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : Integrable f (ENNReal.ofReal (c a) • Measure.dirac a) := by
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      exact integrable_dirac (by simp)
    have h2 : Integrable f (∑ b ∈ s, ENNReal.ofReal (c b) • Measure.dirac b) := by
      clear ih ha
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (Integrable.smul_measure (integrable_dirac (by simp))
          ENNReal.ofReal_ne_top).add_measure iht
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_dirac, smul_eq_mul, ih]

/-- Expectation of a real observable with respect to `ProbabilityTheory.dimerMeasure`. -/
theorem dimerExpect [Fintype V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (f : G.PerfectMatching → ℝ) :
    ∫ M, f M ∂dimerMeasure G w = ∑ M : G.PerfectMatching, dimerProb G w M * f M := by
  rw [dimerMeasure_def, Measure.sum_fintype, integral_finset_sum_smul_dirac]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [ENNReal.toReal_ofReal (dimerProb_nonneg hw M)]

end DimerMeasure

section GaugeTransformation

variable {V : Type u} {G : SimpleGraph V}

/-- Single-vertex gauge transformation multiplying every edge incident to `v` by `c`. -/
def vertexGaugeWeight [DecidableEq V] (w : Sym2 V → ℝ) (v : V) (c : ℝ) (e : Sym2 V) : ℝ :=
  if v ∈ e then c * w e else w e

/-- Unfolding formula for `ProbabilityTheory.vertexGaugeWeight`. -/
theorem vertexGaugeWeight_def [DecidableEq V] (w : Sym2 V → ℝ) (v : V) (c : ℝ) :
    vertexGaugeWeight w v c = fun e ↦ if v ∈ e then c * w e else w e := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.vertexGaugeWeight`. -/
@[simp]
theorem vertexGaugeWeight_apply [DecidableEq V] (w : Sym2 V → ℝ) (v : V) (c : ℝ) (e : Sym2 V) :
    vertexGaugeWeight w v c e = if v ∈ e then c * w e else w e := by
  rfl

/-- Single-vertex gauge transformation scales every perfect matching's weight by `c`. -/
theorem dimerWeight_vertexGaugeWeight [DecidableEq V] (M : G.PerfectMatching)
    (w : Sym2 V → ℝ) (v : V) (c : ℝ) :
    dimerWeight (vertexGaugeWeight w v c) M.edges = c * dimerWeight w M.edges := by
  obtain ⟨e₀, ⟨he₀M, hve₀⟩, huniq⟩ := M.existsUnique_edge_mem v
  rw [dimerWeight_def, dimerWeight_def, ← Finset.mul_prod_erase _ _ he₀M,
    ← Finset.mul_prod_erase _ _ he₀M, vertexGaugeWeight_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd hve₀ h), mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
  have heM : e ∈ M.edges := (Finset.mem_erase.mp he).2
  have hvnot : v ∉ e := fun hve ↦ hne (huniq e ⟨heM, hve⟩)
  rw [vertexGaugeWeight_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hvnot)]

/-- Single-vertex gauge transformation scales the dimer partition function by `c`. -/
theorem dimerPartitionFn_vertexGaugeWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) (c : ℝ) :
    dimerPartitionFn G (vertexGaugeWeight w v c) = c * dimerPartitionFn G w := by
  simp_rw [dimerPartitionFn_def, dimerWeight_vertexGaugeWeight, ← Finset.mul_sum]

/-- Single-vertex gauge transformation with nonzero factor preserves dimer probabilities. -/
theorem dimerProb_vertexGaugeWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) {c : ℝ} (hc : c ≠ 0) (M : G.PerfectMatching) :
    dimerProb G (vertexGaugeWeight w v c) M = dimerProb G w M := by
  rw [dimerProb_def, dimerProb_def, dimerWeight_vertexGaugeWeight,
    dimerPartitionFn_vertexGaugeWeight, mul_div_mul_left _ _ hc]

/-- Single-vertex gauge transformation with nonzero factor preserves the dimer measure. -/
theorem dimerMeasure_vertexGaugeWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) {c : ℝ} (hc : c ≠ 0) :
    dimerMeasure G (vertexGaugeWeight w v c) = dimerMeasure G w := by
  simp_rw [dimerMeasure_def, dimerProb_vertexGaugeWeight G w v hc]

/-- Multi-vertex gauge transformation scaling each edge `s(u, v)` by `g u * g v`. -/
def gaugeWeight (w : Sym2 V → ℝ) (g : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ g u * g v * w s(u, v),
    fun u v ↦ by dsimp only; rw [mul_comm (g u), Sym2.eq_swap]⟩ e

/-- Unfolding formula for `ProbabilityTheory.gaugeWeight`. -/
theorem gaugeWeight_def (w : Sym2 V → ℝ) (g : V → ℝ) :
    gaugeWeight w g = Sym2.lift ⟨fun u v ↦ g u * g v * w s(u, v),
      fun u v ↦ by dsimp only; rw [mul_comm (g u), Sym2.eq_swap]⟩ := by
  rfl

/-- Evaluation of `ProbabilityTheory.gaugeWeight` on an unordered pair `s(u, v)`. -/
@[simp]
theorem gaugeWeight_mk (w : Sym2 V → ℝ) (g : V → ℝ) (u v : V) :
    gaugeWeight w g s(u, v) = g u * g v * w s(u, v) := by
  rfl

/-- Multi-vertex gauge transformation scales every perfect matching's weight by `∏ v, g v`. -/
theorem dimerWeight_gaugeWeight [Fintype V] (M : G.PerfectMatching)
    (w : Sym2 V → ℝ) (g : V → ℝ) :
    dimerWeight (gaugeWeight w g) M.edges = (∏ v : V, g v) * dimerWeight w M.edges := by
  classical
  rw [dimerWeight_def, dimerWeight_def]
  have hterm : ∀ e ∈ M.edges,
      gaugeWeight w g e = (∏ v ∈ e.toFinset, g v) * w e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := M.ne_of_mem he
      rw [gaugeWeight_mk, Sym2.toFinset_mk_eq, Finset.prod_pair hab]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  have hbi : M.edges.biUnion Sym2.toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Sym2.mem_toFinset, Finset.mem_univ, iff_true]
    obtain ⟨e, heM, hxe⟩ := (SimpleGraph.isPerfectMatchingSet_iff.mp M.isPerfectMatching).2 x
    exact ⟨e, heM, hxe⟩
  have hdisj : (M.edges : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne (M.eq_of_mem_of_mem he₁ he₂ (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂))
  rw [← Finset.prod_biUnion hdisj, hbi]

/-- Multi-vertex gauge transformation scales the dimer partition function by `∏ v, g v`. -/
theorem dimerPartitionFn_gaugeWeight [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (g : V → ℝ) :
    dimerPartitionFn G (gaugeWeight w g) = (∏ v : V, g v) * dimerPartitionFn G w := by
  simp_rw [dimerPartitionFn_def, dimerWeight_gaugeWeight, ← Finset.mul_sum]

/-- Multi-vertex gauge transformation with nowhere-vanishing factors preserves probabilities. -/
theorem dimerProb_gaugeWeight [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) {g : V → ℝ} (hg : ∀ v : V, g v ≠ 0)
    (M : G.PerfectMatching) :
    dimerProb G (gaugeWeight w g) M = dimerProb G w M := by
  have hprod : ∏ v : V, g v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg v
  rw [dimerProb_def, dimerProb_def, dimerWeight_gaugeWeight, dimerPartitionFn_gaugeWeight,
    mul_div_mul_left _ _ hprod]

/-- Multi-vertex gauge transformation with nowhere-vanishing factors preserves the dimer measure. -/
theorem dimerMeasure_gaugeWeight [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) {g : V → ℝ} (hg : ∀ v : V, g v ≠ 0) :
    dimerMeasure G (gaugeWeight w g) = dimerMeasure G w := by
  simp_rw [dimerMeasure_def, dimerProb_gaugeWeight G w hg]

end GaugeTransformation

section PendantRemoval

variable {V : Type u} {G : SimpleGraph V}

/-- A pendant edge (incident to a degree-1 vertex `u` with unique neighbor `v`) belongs to every
perfect matching of `G`. -/
theorem mem_edges_of_pendant {u v : V} (hdeg : ∀ x, G.Adj u x → x = v)
    (M : G.PerfectMatching) : s(u, v) ∈ M.edges := by
  obtain ⟨y, hyM, _⟩ := M.existsUnique_partner u
  have hy : y = v := hdeg y (M.adj_of_mem hyM)
  rwa [hy] at hyM

private def subtypeSym2Emb (s : Set V) : Sym2 s ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

/-- Removing a pendant edge `s(u, v)` and its two endpoints induces an explicit bijection between
perfect matchings of `G` and perfect matchings of the induced subgraph on `V \ {u, v}`. -/
noncomputable def pendantRemovalEquiv [DecidableEq V] {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ x, G.Adj u x → x = v) :
    G.PerfectMatching ≃ (G.induce {x : V | x ≠ u ∧ x ≠ v}).PerfectMatching := by
  classical
  let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
  let emb : Sym2 S ↪ Sym2 V := subtypeSym2Emb S
  have hdisj : ∀ (M : G.PerfectMatching) (e : Sym2 V),
      e ∈ M.edges.erase s(u, v) → u ∉ e ∧ v ∉ e := by
    intro M e he
    have hne : e ≠ s(u, v) := (Finset.mem_erase.mp he).1
    have heM : e ∈ M.edges := (Finset.mem_erase.mp he).2
    have huvM : s(u, v) ∈ M.edges := mem_edges_of_pendant hdeg M
    exact ⟨fun hu ↦ hne (M.eq_of_mem_of_mem heM huvM hu (Sym2.mem_mk_left u v)),
      fun hv ↦ hne (M.eq_of_mem_of_mem heM huvM hv (Sym2.mem_mk_right u v))⟩
  let toEdges (M : G.PerfectMatching) : Finset (Sym2 S) :=
    (M.edges.erase s(u, v)).preimage emb (emb.injective.injOn)
  have hmap_toEdges : ∀ (M : G.PerfectMatching),
      (toEdges M).map emb = M.edges.erase s(u, v) := by
    intro M
    ext e
    simp only [toEdges, Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro he
      have ⟨hu, hv⟩ := hdisj M e he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ S := ⟨fun h ↦ hu (h ▸ Sym2.mem_mk_left a b),
          fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)⟩
        have hb : b ∈ S := ⟨fun h ↦ hu (h ▸ Sym2.mem_mk_right a b),
          fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)⟩
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        exact he
  have hnotuv : ∀ (M' : (G.induce S).PerfectMatching) (f : Sym2 S),
      u ∉ emb f ∧ v ∉ emb f := by
    intro _ f
    constructor
    · intro hu
      obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hu
      exact y.2.1 hy
    · intro hv
      obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hv
      exact y.2.2 hy
  refine
    { toFun := fun M ↦
        { edges := toEdges M
          isPerfectMatching := by
            rw [SimpleGraph.isPerfectMatchingSet_iff]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro e he
              have heM : emb e ∈ M.edges := (Finset.mem_erase.mp (Finset.mem_preimage.mp he)).2
              induction e using Sym2.ind with
              | _ a b =>
                simpa [emb, subtypeSym2Emb, SimpleGraph.induce] using M.adj_of_mem heM
            · intro e₁ he₁ e₂ he₂ hne
              rw [Set.disjoint_left]
              intro x hx₁ hx₂
              have hmem₁ : emb e₁ ∈ M.edges :=
                (Finset.mem_erase.mp (Finset.mem_preimage.mp he₁)).2
              have hmem₂ : emb e₂ ∈ M.edges :=
                (Finset.mem_erase.mp (Finset.mem_preimage.mp he₂)).2
              have hEq := M.eq_of_mem_of_mem hmem₁ hmem₂
                (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
              exact hne (emb.injective hEq)
            · intro ⟨x, hxu, hxv⟩
              obtain ⟨e, heM, hxe⟩ :=
                (SimpleGraph.isPerfectMatchingSet_iff.mp M.isPerfectMatching).2 x
              have hene : e ≠ s(u, v) := by
                rintro rfl
                rcases Sym2.mem_iff.mp hxe with rfl | rfl
                · exact hxu rfl
                · exact hxv rfl
              have heEr : e ∈ M.edges.erase s(u, v) := Finset.mem_erase.mpr ⟨hene, heM⟩
              rw [← hmap_toEdges M, Finset.mem_map] at heEr
              obtain ⟨f, hf, rfl⟩ := heEr
              refine ⟨f, hf, ?_⟩
              obtain ⟨y, hyf, hyx⟩ := Sym2.mem_map.mp hxe
              have : y = ⟨x, hxu, hxv⟩ := Subtype.ext hyx
              exact this ▸ hyf }
      invFun := fun M' ↦
        { edges := insert s(u, v) (M'.edges.map emb)
          isPerfectMatching := by
            rw [SimpleGraph.isPerfectMatchingSet_iff]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro e he
              simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff,
                Set.mem_image, Finset.mem_coe] at he
              rcases he with rfl | ⟨f, hf, rfl⟩
              · exact huv
              · induction f using Sym2.ind with
                | _ a b =>
                  simpa [emb, subtypeSym2Emb] using M'.adj_of_mem hf
            · intro e₁ he₁ e₂ he₂ hne
              rw [Set.disjoint_left]
              intro x hx₁ hx₂
              simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff,
                Set.mem_image, Finset.mem_coe] at he₁ he₂
              rcases he₁ with rfl | ⟨f₁, hf₁, rfl⟩ <;> rcases he₂ with rfl | ⟨f₂, hf₂, rfl⟩
              · exact hne rfl
              · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
                · exact (hnotuv M' f₂).1 hx₂
                · exact (hnotuv M' f₂).2 hx₂
              · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
                · exact (hnotuv M' f₁).1 hx₁
                · exact (hnotuv M' f₁).2 hx₁
              · obtain ⟨y₁, hy₁, rfl⟩ := Sym2.mem_map.mp hx₁
                obtain ⟨y₂, hy₂, hyEq⟩ := Sym2.mem_map.mp hx₂
                have : y₁ = y₂ := Subtype.ext hyEq.symm
                subst this
                exact hne (congrArg emb (M'.eq_of_mem_of_mem hf₁ hf₂ hy₁ hy₂))
            · intro x
              by_cases hxu : x = u
              · subst hxu
                exact ⟨s(x, v), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
              · by_cases hxv : x = v
                · subst hxv
                  exact ⟨s(u, x), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
                · obtain ⟨f, hfM', hxf⟩ :=
                    (SimpleGraph.isPerfectMatchingSet_iff.mp M'.isPerfectMatching).2 ⟨x, hxu, hxv⟩
                  refine ⟨emb f, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hfM'), ?_⟩
                  exact Sym2.mem_map.mpr ⟨⟨x, hxu, hxv⟩, hxf, rfl⟩ }
      left_inv := fun M ↦ by
        apply SimpleGraph.PerfectMatching.ext
        change insert s(u, v) ((toEdges M).map emb) = M.edges
        rw [hmap_toEdges M, Finset.insert_erase (mem_edges_of_pendant hdeg M)]
      right_inv := fun M' ↦ by
        apply SimpleGraph.PerfectMatching.ext
        apply Finset.map_injective emb
        have hnotmem : s(u, v) ∉ M'.edges.map emb := by
          intro h
          obtain ⟨f, _, hf⟩ := Finset.mem_map.mp h
          have hu : u ∈ emb f := by rw [hf]; exact Sym2.mem_mk_left u v
          exact (hnotuv M' f).1 hu
        change (toEdges ⟨insert s(u, v) (M'.edges.map emb), _⟩).map emb = M'.edges.map emb
        rw [hmap_toEdges, Finset.erase_insert hnotmem] }

/-- Unfolding formula for the edge set under `pendantRemovalEquiv`. -/
theorem pendantRemovalEquiv_def [DecidableEq V] {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ x, G.Adj u x → x = v) (M : G.PerfectMatching) :
    (pendantRemovalEquiv huv hdeg M).edges =
      (M.edges.erase s(u, v)).preimage (Sym2.map Subtype.val)
        (Sym2.map.injective Subtype.val_injective).injOn := by
  rfl

/-- Unfolding formula for the edge set under the inverse of `pendantRemovalEquiv`. -/
theorem edges_pendantRemovalEquiv_symm [DecidableEq V] {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ x, G.Adj u x → x = v)
    (M' : (G.induce {x : V | x ≠ u ∧ x ≠ v}).PerfectMatching) :
    ((pendantRemovalEquiv huv hdeg).symm M').edges =
      insert s(u, v) (M'.edges.map ⟨Sym2.map Subtype.val,
        Sym2.map.injective Subtype.val_injective⟩) := by
  rfl

/-- Dimer weights factor by `w s(u, v)` under pendant edge removal. -/
theorem dimerWeight_pendantRemovalEquiv [DecidableEq V] {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ x, G.Adj u x → x = v) (w : Sym2 V → ℝ) (M : G.PerfectMatching) :
    dimerWeight w M.edges =
      w s(u, v) * dimerWeight (fun e ↦ w (Sym2.map Subtype.val e))
        (pendantRemovalEquiv huv hdeg M).edges := by
  set M' := pendantRemovalEquiv huv hdeg M
  have hM : M = (pendantRemovalEquiv huv hdeg).symm M' :=
    ((pendantRemovalEquiv huv hdeg).symm_apply_apply M).symm
  rw [hM, edges_pendantRemovalEquiv_symm]
  have hnotmem : s(u, v) ∉ M'.edges.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro h
    obtain ⟨f, _, hf⟩ := Finset.mem_map.mp h
    have hf' : Sym2.map Subtype.val f = s(u, v) := hf
    have hu : u ∈ Sym2.map Subtype.val f := by rw [hf']; exact Sym2.mem_mk_left u v
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hu
    exact y.2.1 hy
  rw [dimerWeight_insert _ hnotmem, dimerWeight_def, dimerWeight_def, Finset.prod_map]
  rfl

/-- The dimer partition function factors by `w s(u, v)` under pendant edge removal. -/
theorem dimerPartitionFn_pendantRemoval [Fintype V] [DecidableEq V] {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ x, G.Adj u x → x = v) (w : Sym2 V → ℝ) :
    dimerPartitionFn G w =
      w s(u, v) * dimerPartitionFn (G.induce {x : V | x ≠ u ∧ x ≠ v})
        (fun e ↦ w (Sym2.map Subtype.val e)) := by
  rw [dimerPartitionFn_def, dimerPartitionFn_def, Finset.mul_sum]
  refine Fintype.sum_equiv (pendantRemovalEquiv huv hdeg) _ _ fun M ↦ ?_
  exact dimerWeight_pendantRemovalEquiv huv hdeg w M

end PendantRemoval

section Witness

private def cycleFourMatchA : (SimpleGraph.cycleGraph 4).PerfectMatching where
  edges := {s(0, 1), s(2, 3)}
  isPerfectMatching := by
    rw [SimpleGraph.isPerfectMatchingSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> decide
    · intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
      · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
      · exact (hne rfl).elim
    · intro x
      fin_cases x
      · exact ⟨s(0, 1), by simp, by simp⟩
      · exact ⟨s(0, 1), by simp, by simp⟩
      · exact ⟨s(2, 3), by simp, by simp⟩
      · exact ⟨s(2, 3), by simp, by simp⟩

private def cycleFourMatchB : (SimpleGraph.cycleGraph 4).PerfectMatching where
  edges := {s(1, 2), s(3, 0)}
  isPerfectMatching := by
    rw [SimpleGraph.isPerfectMatchingSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> decide
    · intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
      · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp at hx₁ hx₂
      · exact (hne rfl).elim
    · intro x
      fin_cases x
      · exact ⟨s(3, 0), by simp, by simp⟩
      · exact ⟨s(1, 2), by simp, by simp⟩
      · exact ⟨s(1, 2), by simp, by simp⟩
      · exact ⟨s(3, 0), by simp, by simp⟩

private lemma cycleFourMatch_eq_or (M : (SimpleGraph.cycleGraph 4).PerfectMatching) :
    M = cycleFourMatchA ∨ M = cycleFourMatchB := by
  obtain ⟨y, hyM, _⟩ := M.existsUnique_partner 0
  have hadj : (SimpleGraph.cycleGraph 4).Adj 0 y := M.adj_of_mem hyM
  fin_cases y
  · exact absurd hadj (by decide)
  · left
    apply SimpleGraph.PerfectMatching.ext
    obtain ⟨z, hzM, _⟩ := M.existsUnique_partner 2
    have h2 : (SimpleGraph.cycleGraph 4).Adj 2 z := M.adj_of_mem hzM
    have hz3 : z = 3 := by
      fin_cases z
      · exact absurd h2 (by decide)
      · exfalso
        have hEq := M.eq_of_mem_of_mem hzM hyM (Sym2.mem_mk_right 2 1) (Sym2.mem_mk_right 0 1)
        exact absurd hEq (by decide)
      · exact absurd h2 (by decide)
      · rfl
    subst hz3
    ext e
    simp only [cycleFourMatchA, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro heM
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a
        · left; exact M.eq_of_mem_of_mem heM hyM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        · left; exact M.eq_of_mem_of_mem heM hyM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · right; exact M.eq_of_mem_of_mem heM hzM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        · right; exact M.eq_of_mem_of_mem heM hzM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    · rintro (rfl | rfl)
      · exact hyM
      · exact hzM
  · exact absurd hadj (by decide)
  · right
    apply SimpleGraph.PerfectMatching.ext
    obtain ⟨z, hzM, _⟩ := M.existsUnique_partner 1
    have h1 : (SimpleGraph.cycleGraph 4).Adj 1 z := M.adj_of_mem hzM
    have hz2 : z = 2 := by
      fin_cases z
      · exfalso
        have hEq := M.eq_of_mem_of_mem hzM hyM (Sym2.mem_mk_right 1 0) (Sym2.mem_mk_left 0 3)
        exact absurd hEq (by decide)
      · exact absurd h1 (by decide)
      · rfl
      · exact absurd h1 (by decide)
    subst hz2
    have h30 : s((3 : Fin 4), 0) ∈ M.edges := by rwa [Sym2.eq_swap]
    ext e
    simp only [cycleFourMatchB, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro heM
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a
        · right; exact M.eq_of_mem_of_mem heM h30 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · left; exact M.eq_of_mem_of_mem heM hzM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        · left; exact M.eq_of_mem_of_mem heM hzM (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · right; exact M.eq_of_mem_of_mem heM h30 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    · rintro (rfl | rfl)
      · exact hzM
      · exact h30

/-- Exact evaluation of the dimer partition function on the 4-cycle `C₄`:
`Z(C₄, w) = w(0,1) w(2,3) + w(1,2) w(3,0)`. -/
theorem dimerPartitionFn_cycleGraph_four (w : Sym2 (Fin 4) → ℝ) :
    dimerPartitionFn (SimpleGraph.cycleGraph 4) w =
      w s(0, 1) * w s(2, 3) + w s(1, 2) * w s(3, 0) := by
  have huniv : (Finset.univ : Finset (SimpleGraph.cycleGraph 4).PerfectMatching) =
      {cycleFourMatchA, cycleFourMatchB} := by
    ext M
    simp [cycleFourMatch_eq_or]
  have hne : cycleFourMatchA ≠ cycleFourMatchB := by
    intro h
    have hmem : s((0 : Fin 4), 1) ∈ cycleFourMatchB.edges := by
      rw [← h]; simp [cycleFourMatchA]
    simp [cycleFourMatchB] at hmem
  rw [dimerPartitionFn_def, huniv, Finset.sum_pair hne, dimerWeight_def, dimerWeight_def]
  simp only [cycleFourMatchA, cycleFourMatchB]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide)]

end Witness

end ProbabilityTheory
