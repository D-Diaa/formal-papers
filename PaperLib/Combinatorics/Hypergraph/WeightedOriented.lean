module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

/-!
# Weighted Oriented Hypergraphs

This module develops reusable combinatorial infrastructure for weighted oriented hypergraphs
`OH = (V, E, w)`, where each oriented hyperedge `e = (e.1, e.2)` is an ordered pair of disjoint
finite vertex subsets `e.1, e.2 : Finset V` equipped with a nonnegative real weight `w e` vanishing
outside `OH.edges`.

## Main declarations

* `PaperLib.Hypergraph.WeightedOrientedHypergraph`: weighted oriented hypergraph structure with
  finite edge set `edges`, disjointness of input/output sides, nonnegative real weights, and
  support condition, with extensionality `PaperLib.Hypergraph.WeightedOrientedHypergraph.ext`.
* `PaperLib.Hypergraph.WeightedOrientedHypergraph.opposite`: reversal of all oriented hyperedges,
  with involutivity `opposite_opposite`.
* `PaperLib.Hypergraph.WeightedOrientedHypergraph.IsSymmetric`: symmetry under edge reversal and
  its characterization `isSymmetric_iff_eq_opposite`.
* `PaperLib.Hypergraph.WeightedOrientedHypergraph.inNeighborhood`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.outNeighborhood`: finite sets of oriented
  hyperedges whose input or output side contains a given vertex.
* `PaperLib.Hypergraph.WeightedOrientedHypergraph.HasNonemptySides`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.IsPosWeighted`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.IsGraphLike`: structural regularity predicates
  and preservation under `opposite`.
* `PaperLib.Hypergraph.WeightedOrientedHypergraph.toUnitGraphExpansion`: unit-weight graph
  expansion replacing each oriented hyperedge `(e.1, e.2)` by all singleton pairs `({u}, {v})` with
  `u ∈ e.1` and `v ∈ e.2`, together with `isGraphLike_toUnitGraphExpansion`,
  `isPosWeighted_toUnitGraphExpansion`, and `isSymmetric_toUnitGraphExpansion`.
* `PaperLib.Hypergraph.WeightedOrientedHypergraph.sum_inNeighborhood_eq_sum_edges_sum_in`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.sum_outNeighborhood_eq_sum_edges_sum_out`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.IsSymmetric.sum_edges_swap_eq`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.IsSymmetric.two_nsmul_sum_edges_eq_sum_add_swap`,
  `PaperLib.Hypergraph.WeightedOrientedHypergraph.IsSymmetric.two_mul_sum_edges_eq_sum_add_swap`:
  finite double-summation and symmetry summation identities.
-/

public section

namespace PaperLib.Hypergraph

/-- A weighted oriented hypergraph on vertex type `V`, consisting of a finite set `edges` of
oriented hyperedges `(e.1, e.2)` with disjoint input and output sides, together with a nonnegative
real weight function `weight` supported on `edges`. -/
structure WeightedOrientedHypergraph (V : Type*) where
  /-- The finite set of oriented hyperedges `(e_in, e_out)`. -/
  edges : Finset (Finset V × Finset V)
  /-- Every oriented hyperedge has disjoint input and output sides. -/
  disjoint : ∀ e ∈ edges, Disjoint e.1 e.2
  /-- The nonnegative real weight function on pairs of finite vertex subsets. -/
  weight : Finset V × Finset V → ℝ
  /-- Every edge weight is nonnegative. -/
  weight_nonneg : ∀ e, 0 ≤ weight e
  /-- Weights vanish outside `edges`. -/
  weight_eq_zero_of_notMem : ∀ e, e ∉ edges → weight e = 0

namespace WeightedOrientedHypergraph

section Basic

variable {V : Type*}

/-- Two weighted oriented hypergraphs on `V` are equal if and only if they have the same edge set
and the same weight function. -/
@[ext]
theorem ext {OH₁ OH₂ : WeightedOrientedHypergraph V}
    (h_edges : OH₁.edges = OH₂.edges) (h_weight : OH₁.weight = OH₂.weight) :
    OH₁ = OH₂ := by
  cases OH₁
  cases OH₂
  simp only [mk.injEq]
  exact ⟨h_edges, h_weight⟩

/-- The opposite weighted oriented hypergraph obtained by swapping the input and output sides of
every oriented hyperedge. -/
def opposite [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    WeightedOrientedHypergraph V where
  edges := OH.edges.image Prod.swap
  disjoint e he := by
    rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
    exact (OH.disjoint f hf).symm
  weight e := OH.weight e.swap
  weight_nonneg e := OH.weight_nonneg e.swap
  weight_eq_zero_of_notMem e he := by
    apply OH.weight_eq_zero_of_notMem
    intro hswap
    exact he (Finset.mem_image.mpr ⟨e.swap, hswap, Prod.swap_swap e⟩)

/-- The edge set of `OH.opposite` is the image of `OH.edges` under `Prod.swap`. -/
theorem opposite_edges [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    OH.opposite.edges = OH.edges.image Prod.swap := by rfl

/-- Membership in `OH.opposite.edges` corresponds to membership of the swapped edge in
`OH.edges`. -/
@[simp, grind =]
theorem mem_opposite_edges_iff [DecidableEq V] (OH : WeightedOrientedHypergraph V)
    (e : Finset V × Finset V) :
    e ∈ OH.opposite.edges ↔ e.swap ∈ OH.edges := by
  simp only [opposite_edges, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa [Prod.swap_swap] using hf
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩

/-- The weight of `e` in `OH.opposite` equals the weight of `e.swap` in `OH`. -/
@[simp, grind =]
theorem opposite_weight [DecidableEq V] (OH : WeightedOrientedHypergraph V)
    (e : Finset V × Finset V) :
    OH.opposite.weight e = OH.weight e.swap := by rfl

/-- Taking the opposite weighted oriented hypergraph twice recovers the original hypergraph. -/
@[simp]
theorem opposite_opposite [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    OH.opposite.opposite = OH := by
  ext e
  · rw [mem_opposite_edges_iff, mem_opposite_edges_iff, Prod.swap_swap]
  · rw [opposite_weight, opposite_weight, Prod.swap_swap]

/-- A weighted oriented hypergraph is symmetric if its edge set is closed under swapping input and
output sides and its weights are invariant under swapping. -/
def IsSymmetric (OH : WeightedOrientedHypergraph V) : Prop :=
  (∀ e ∈ OH.edges, e.swap ∈ OH.edges) ∧ (∀ e ∈ OH.edges, OH.weight e.swap = OH.weight e)

/-- Definitional unfolding of `WeightedOrientedHypergraph.IsSymmetric`. -/
theorem isSymmetric_def (OH : WeightedOrientedHypergraph V) :
    OH.IsSymmetric ↔
      (∀ e ∈ OH.edges, e.swap ∈ OH.edges) ∧ (∀ e ∈ OH.edges, OH.weight e.swap = OH.weight e) :=
  Iff.rfl

/-- In a symmetric weighted oriented hypergraph, the reversed edge of any edge also belongs to
`OH.edges`. -/
theorem IsSymmetric.mem_swap {OH : WeightedOrientedHypergraph V} (h : OH.IsSymmetric)
    {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    e.swap ∈ OH.edges :=
  h.1 e he

/-- In a symmetric weighted oriented hypergraph, the reversed edge of any edge has the same weight
as the original edge. -/
theorem IsSymmetric.weight_swap {OH : WeightedOrientedHypergraph V} (h : OH.IsSymmetric)
    {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    OH.weight e.swap = OH.weight e :=
  h.2 e he

/-- A weighted oriented hypergraph is symmetric if and only if it equals its opposite. -/
theorem isSymmetric_iff_eq_opposite [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    OH.IsSymmetric ↔ OH = OH.opposite := by
  constructor
  · intro h
    ext e
    · simp only [mem_opposite_edges_iff]
      exact ⟨fun he ↦ h.mem_swap he, fun he ↦ by simpa using h.mem_swap he⟩
    · by_cases he : e ∈ OH.edges
      · simp [opposite_weight, h.weight_swap he]
      · have hswap : e.swap ∉ OH.edges := fun hs ↦ he (by simpa using h.mem_swap hs)
        simp [opposite_weight, OH.weight_eq_zero_of_notMem e he,
          OH.weight_eq_zero_of_notMem e.swap hswap]
  · intro h
    refine ⟨?_, ?_⟩
    · intro e he
      have he' : e ∈ OH.opposite.edges := by rwa [← h]
      exact (OH.mem_opposite_edges_iff e).mp he'
    · intro e _
      have hw : OH.weight e = OH.opposite.weight e := congrArg (fun H ↦ H.weight e) h
      exact hw.symm

/-- The opposite of a symmetric weighted oriented hypergraph is symmetric. -/
theorem IsSymmetric.opposite [DecidableEq V] {OH : WeightedOrientedHypergraph V}
    (h : OH.IsSymmetric) :
    OH.opposite.IsSymmetric := by
  have heq : OH = OH.opposite := (OH.isSymmetric_iff_eq_opposite).mp h
  simpa [← heq] using h

/-- The in-neighborhood of a vertex `u`, consisting of all oriented hyperedges of `OH` whose input
side contains `u`. -/
def inNeighborhood [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V) :
    Finset (Finset V × Finset V) :=
  OH.edges.filter (fun e ↦ u ∈ e.1)

/-- Definitional unfolding of `WeightedOrientedHypergraph.inNeighborhood`. -/
theorem inNeighborhood_def [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V) :
    OH.inNeighborhood u = OH.edges.filter (fun e ↦ u ∈ e.1) := by rfl

/-- An oriented hyperedge belongs to `OH.inNeighborhood u` if and only if it belongs to `OH.edges`
and `u` lies in its input side. -/
@[simp, grind =]
theorem mem_inNeighborhood_iff [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V)
    (e : Finset V × Finset V) :
    e ∈ OH.inNeighborhood u ↔ e ∈ OH.edges ∧ u ∈ e.1 := by
  simp [inNeighborhood_def]

/-- Every in-neighborhood is a subset of `OH.edges`. -/
theorem inNeighborhood_subset_edges [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V) :
    OH.inNeighborhood u ⊆ OH.edges :=
  Finset.filter_subset _ _

/-- The out-neighborhood of a vertex `u`, consisting of all oriented hyperedges of `OH` whose
output side contains `u`. -/
def outNeighborhood [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V) :
    Finset (Finset V × Finset V) :=
  OH.edges.filter (fun e ↦ u ∈ e.2)

/-- Definitional unfolding of `WeightedOrientedHypergraph.outNeighborhood`. -/
theorem outNeighborhood_def [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V) :
    OH.outNeighborhood u = OH.edges.filter (fun e ↦ u ∈ e.2) := by rfl

/-- An oriented hyperedge belongs to `OH.outNeighborhood u` if and only if it belongs to
`OH.edges` and `u` lies in its output side. -/
@[simp, grind =]
theorem mem_outNeighborhood_iff [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V)
    (e : Finset V × Finset V) :
    e ∈ OH.outNeighborhood u ↔ e ∈ OH.edges ∧ u ∈ e.2 := by
  simp [outNeighborhood_def]

/-- Every out-neighborhood is a subset of `OH.edges`. -/
theorem outNeighborhood_subset_edges [DecidableEq V] (OH : WeightedOrientedHypergraph V) (u : V) :
    OH.outNeighborhood u ⊆ OH.edges :=
  Finset.filter_subset _ _

/-- The out-neighborhood of `u` in `OH` is the image under `Prod.swap` of the in-neighborhood of
`u` in `OH.opposite`. -/
theorem outNeighborhood_eq_image_inNeighborhood_opposite [DecidableEq V]
    (OH : WeightedOrientedHypergraph V) (u : V) :
    OH.outNeighborhood u = (OH.opposite.inNeighborhood u).image Prod.swap := by
  ext e
  simp only [mem_outNeighborhood_iff, Finset.mem_image, mem_inNeighborhood_iff,
    mem_opposite_edges_iff]
  constructor
  · intro ⟨he, hu⟩
    refine ⟨e.swap, ⟨?_, hu⟩, Prod.swap_swap e⟩
    simpa using he
  · rintro ⟨f, ⟨hf, hu⟩, rfl⟩
    exact ⟨hf, hu⟩

/-- A weighted oriented hypergraph has nonempty sides if every oriented hyperedge has both a
nonempty input side and a nonempty output side. -/
def HasNonemptySides (OH : WeightedOrientedHypergraph V) : Prop :=
  ∀ e ∈ OH.edges, e.1.Nonempty ∧ e.2.Nonempty

/-- Definitional unfolding of `WeightedOrientedHypergraph.HasNonemptySides`. -/
theorem hasNonemptySides_def (OH : WeightedOrientedHypergraph V) :
    OH.HasNonemptySides ↔ ∀ e ∈ OH.edges, e.1.Nonempty ∧ e.2.Nonempty :=
  Iff.rfl

/-- In a weighted oriented hypergraph with nonempty sides, every edge has nonempty input side. -/
theorem HasNonemptySides.in_nonempty {OH : WeightedOrientedHypergraph V}
    (h : OH.HasNonemptySides) {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    e.1.Nonempty :=
  (h e he).1

/-- In a weighted oriented hypergraph with nonempty sides, every edge has nonempty output side. -/
theorem HasNonemptySides.out_nonempty {OH : WeightedOrientedHypergraph V}
    (h : OH.HasNonemptySides) {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    e.2.Nonempty :=
  (h e he).2

/-- In a weighted oriented hypergraph with nonempty sides, every edge has positive input
cardinality. -/
theorem HasNonemptySides.in_card_pos {OH : WeightedOrientedHypergraph V}
    (h : OH.HasNonemptySides) {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    0 < e.1.card :=
  Finset.card_pos.mpr (h.in_nonempty he)

/-- In a weighted oriented hypergraph with nonempty sides, every edge has positive output
cardinality. -/
theorem HasNonemptySides.out_card_pos {OH : WeightedOrientedHypergraph V}
    (h : OH.HasNonemptySides) {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    0 < e.2.card :=
  Finset.card_pos.mpr (h.out_nonempty he)

/-- The opposite of a weighted oriented hypergraph with nonempty sides also has nonempty sides. -/
theorem HasNonemptySides.opposite [DecidableEq V] {OH : WeightedOrientedHypergraph V}
    (h : OH.HasNonemptySides) :
    OH.opposite.HasNonemptySides := by
  intro e he
  have hswap : e.swap ∈ OH.edges := (OH.mem_opposite_edges_iff e).mp he
  exact ⟨(h e.swap hswap).2, (h e.swap hswap).1⟩

/-- A weighted oriented hypergraph is positively weighted if every edge in `OH.edges` has strictly
positive weight. -/
def IsPosWeighted (OH : WeightedOrientedHypergraph V) : Prop :=
  ∀ e ∈ OH.edges, 0 < OH.weight e

/-- Definitional unfolding of `WeightedOrientedHypergraph.IsPosWeighted`. -/
theorem isPosWeighted_def (OH : WeightedOrientedHypergraph V) :
    OH.IsPosWeighted ↔ ∀ e ∈ OH.edges, 0 < OH.weight e :=
  Iff.rfl

/-- In a positively weighted oriented hypergraph, every edge in `OH.edges` has strictly positive
weight. -/
theorem IsPosWeighted.weight_pos {OH : WeightedOrientedHypergraph V}
    (h : OH.IsPosWeighted) {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    0 < OH.weight e :=
  h e he

/-- The opposite of a positively weighted oriented hypergraph is positively weighted. -/
theorem IsPosWeighted.opposite [DecidableEq V] {OH : WeightedOrientedHypergraph V}
    (h : OH.IsPosWeighted) :
    OH.opposite.IsPosWeighted := by
  intro e he
  exact h e.swap ((OH.mem_opposite_edges_iff e).mp he)

/-- A weighted oriented hypergraph is graph-like if every edge has singleton input and output
sides (`e.1.card = 1` and `e.2.card = 1`). -/
def IsGraphLike (OH : WeightedOrientedHypergraph V) : Prop :=
  ∀ e ∈ OH.edges, e.1.card = 1 ∧ e.2.card = 1

/-- Definitional unfolding of `WeightedOrientedHypergraph.IsGraphLike`. -/
theorem isGraphLike_def (OH : WeightedOrientedHypergraph V) :
    OH.IsGraphLike ↔ ∀ e ∈ OH.edges, e.1.card = 1 ∧ e.2.card = 1 :=
  Iff.rfl

/-- Every graph-like weighted oriented hypergraph has nonempty sides. -/
theorem IsGraphLike.hasNonemptySides {OH : WeightedOrientedHypergraph V}
    (h : OH.IsGraphLike) :
    OH.HasNonemptySides := by
  intro e he
  rcases h e he with ⟨h1, h2⟩
  exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega)⟩

/-- In a graph-like weighted oriented hypergraph, any vertex `u` in the input side of an edge `e`
uniquely determines `e.1 = {u}`. -/
theorem IsGraphLike.in_eq_singleton_of_mem {OH : WeightedOrientedHypergraph V}
    (h : OH.IsGraphLike) {e : Finset V × Finset V} (he : e ∈ OH.edges)
    {u : V} (hu : u ∈ e.1) :
    e.1 = {u} := by
  rcases Finset.card_eq_one.mp (h e he).1 with ⟨x, hx⟩
  have hux : u = x := by
    rw [hx, Finset.mem_singleton] at hu
    exact hu
  rw [hx, hux]

/-- In a graph-like weighted oriented hypergraph, the output side of every edge is a unique
singleton `{v}`. -/
theorem IsGraphLike.exists_unique_out {OH : WeightedOrientedHypergraph V}
    (h : OH.IsGraphLike) {e : Finset V × Finset V} (he : e ∈ OH.edges) :
    ∃! v : V, e.2 = {v} := by
  rcases Finset.card_eq_one.mp (h e he).2 with ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  intro w hw
  have hmem : w ∈ ({v} : Finset V) := by
    rw [← hv, hw]
    exact Finset.mem_singleton_self w
  exact Finset.mem_singleton.mp hmem

/-- The opposite of a graph-like weighted oriented hypergraph is graph-like. -/
theorem IsGraphLike.opposite [DecidableEq V] {OH : WeightedOrientedHypergraph V}
    (h : OH.IsGraphLike) :
    OH.opposite.IsGraphLike := by
  intro e he
  have hswap : e.swap ∈ OH.edges := (OH.mem_opposite_edges_iff e).mp he
  exact ⟨(h e.swap hswap).2, (h e.swap hswap).1⟩

/-- The unit-weight graph expansion of `OH`, replacing each oriented hyperedge `(e.1, e.2)` by all
singleton pairs `({u}, {v})` with `u ∈ e.1` and `v ∈ e.2`, each assigned unit weight `1`. -/
def toUnitGraphExpansion [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    WeightedOrientedHypergraph V where
  edges := OH.edges.biUnion (fun e ↦ (e.1 ×ˢ e.2).image (fun p ↦ ({p.1}, {p.2})))
  disjoint := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfe⟩
    rcases Finset.mem_image.mp hfe with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    have hne : u ≠ v := fun hEq ↦ by
      subst hEq
      exact Finset.disjoint_left.mp (OH.disjoint e he) hu hv
    exact Finset.disjoint_singleton.mpr hne
  weight f :=
    if f ∈ OH.edges.biUnion (fun e ↦ (e.1 ×ˢ e.2).image (fun p ↦ ({p.1}, {p.2})))
    then 1 else 0
  weight_nonneg f := by
    split_ifs <;> norm_num
  weight_eq_zero_of_notMem f hf := by
    simp [hf]

/-- Membership in the edge set of `OH.toUnitGraphExpansion`. -/
theorem mem_toUnitGraphExpansion_edges_iff [DecidableEq V] (OH : WeightedOrientedHypergraph V)
    (f : Finset V × Finset V) :
    f ∈ OH.toUnitGraphExpansion.edges ↔
      ∃ e ∈ OH.edges, ∃ u ∈ e.1, ∃ v ∈ e.2, f = ({u}, {v}) := by
  simp only [toUnitGraphExpansion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨e, he, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨e, he, u, hu, v, hv, rfl⟩
  · rintro ⟨e, he, u, hu, v, hv, rfl⟩
    exact ⟨e, he, (u, v), ⟨hu, hv⟩, rfl⟩

/-- Every edge of `OH.toUnitGraphExpansion` has weight `1`. -/
@[simp]
theorem toUnitGraphExpansion_weight_of_mem [DecidableEq V] (OH : WeightedOrientedHypergraph V)
    {f : Finset V × Finset V} (hf : f ∈ OH.toUnitGraphExpansion.edges) :
    OH.toUnitGraphExpansion.weight f = 1 := by
  simp only [toUnitGraphExpansion] at hf ⊢
  simp [hf]

/-- The unit-weight graph expansion is always graph-like. -/
theorem isGraphLike_toUnitGraphExpansion [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    OH.toUnitGraphExpansion.IsGraphLike := by
  intro f hf
  rcases (OH.mem_toUnitGraphExpansion_edges_iff f).mp hf with ⟨_, _, u, _, v, _, rfl⟩
  simp

/-- The unit-weight graph expansion is always positively weighted. -/
theorem isPosWeighted_toUnitGraphExpansion [DecidableEq V] (OH : WeightedOrientedHypergraph V) :
    OH.toUnitGraphExpansion.IsPosWeighted := by
  intro f hf
  rw [OH.toUnitGraphExpansion_weight_of_mem hf]
  norm_num

/-- The unit-weight graph expansion preserves symmetry. -/
theorem isSymmetric_toUnitGraphExpansion [DecidableEq V] {OH : WeightedOrientedHypergraph V}
    (h : OH.IsSymmetric) :
    OH.toUnitGraphExpansion.IsSymmetric := by
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases (OH.mem_toUnitGraphExpansion_edges_iff f).mp hf with ⟨e, he, u, hu, v, hv, rfl⟩
    exact (OH.mem_toUnitGraphExpansion_edges_iff ({v}, {u})).mpr
      ⟨e.swap, h.mem_swap he, v, hv, u, hu, rfl⟩
  · intro f hf
    rcases (OH.mem_toUnitGraphExpansion_edges_iff f).mp hf with ⟨e, he, u, hu, v, hv, rfl⟩
    have hswap : ({v}, {u}) ∈ OH.toUnitGraphExpansion.edges :=
      (OH.mem_toUnitGraphExpansion_edges_iff ({v}, {u})).mpr
        ⟨e.swap, h.mem_swap he, v, hv, u, hu, rfl⟩
    rw [OH.toUnitGraphExpansion_weight_of_mem hf]
    simpa [Prod.swap] using OH.toUnitGraphExpansion_weight_of_mem hswap

end Basic

section Summation

variable {V M : Type*} [AddCommMonoid M]

/-- Double-summation identity exchanging vertex sums over in-neighborhoods and edge sums over
input sides on a finite vertex type. -/
theorem sum_inNeighborhood_eq_sum_edges_sum_in [DecidableEq V] [Fintype V]
    (OH : WeightedOrientedHypergraph V) (F : V → Finset V × Finset V → M) :
    ∑ u : V, ∑ e ∈ OH.inNeighborhood u, F u e = ∑ e ∈ OH.edges, ∑ u ∈ e.1, F u e := by
  calc
    ∑ u : V, ∑ e ∈ OH.inNeighborhood u, F u e
        = ∑ u : V, ∑ e ∈ OH.edges, if u ∈ e.1 then F u e else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [OH.inNeighborhood_def u, Finset.sum_filter]
    _ = ∑ e ∈ OH.edges, ∑ u : V, if u ∈ e.1 then F u e else 0 := Finset.sum_comm
    _ = ∑ e ∈ OH.edges, ∑ u ∈ e.1, F u e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp

/-- Double-summation identity exchanging vertex sums over out-neighborhoods and edge sums over
output sides on a finite vertex type. -/
theorem sum_outNeighborhood_eq_sum_edges_sum_out [DecidableEq V] [Fintype V]
    (OH : WeightedOrientedHypergraph V) (F : V → Finset V × Finset V → M) :
    ∑ u : V, ∑ e ∈ OH.outNeighborhood u, F u e = ∑ e ∈ OH.edges, ∑ u ∈ e.2, F u e := by
  calc
    ∑ u : V, ∑ e ∈ OH.outNeighborhood u, F u e
        = ∑ u : V, ∑ e ∈ OH.edges, if u ∈ e.2 then F u e else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [OH.outNeighborhood_def u, Finset.sum_filter]
    _ = ∑ e ∈ OH.edges, ∑ u : V, if u ∈ e.2 then F u e else 0 := Finset.sum_comm
    _ = ∑ e ∈ OH.edges, ∑ u ∈ e.2, F u e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp

/-- On a symmetric weighted oriented hypergraph, summing any function over reversed edges yields
the same total as summing over the original edges. -/
theorem IsSymmetric.sum_edges_swap_eq {OH : WeightedOrientedHypergraph V}
    (h : OH.IsSymmetric) (G : Finset V × Finset V → M) :
    ∑ e ∈ OH.edges, G e.swap = ∑ e ∈ OH.edges, G e := by
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro e he
    exact h.mem_swap he
  · intro e₁ _ e₂ _ hEq
    exact Prod.swap_injective hEq
  · intro e he
    exact ⟨e.swap, h.mem_swap he, Prod.swap_swap e⟩
  · intro _ _
    rfl

/-- On a symmetric weighted oriented hypergraph, twice a sum over `OH.edges` equals the sum of
`G e + G e.swap`. -/
theorem IsSymmetric.two_nsmul_sum_edges_eq_sum_add_swap {OH : WeightedOrientedHypergraph V}
    (h : OH.IsSymmetric) (G : Finset V × Finset V → M) :
    2 • ∑ e ∈ OH.edges, G e = ∑ e ∈ OH.edges, (G e + G e.swap) := by
  rw [two_nsmul, Finset.sum_add_distrib, h.sum_edges_swap_eq G]

end Summation

section SemiringSummation

variable {V R : Type*} [Semiring R]

/-- On a symmetric weighted oriented hypergraph, twice a sum over `OH.edges` equals the sum of
`G e + G e.swap`. -/
theorem IsSymmetric.two_mul_sum_edges_eq_sum_add_swap {OH : WeightedOrientedHypergraph V}
    (h : OH.IsSymmetric) (G : Finset V × Finset V → R) :
    2 * ∑ e ∈ OH.edges, G e = ∑ e ∈ OH.edges, (G e + G e.swap) := by
  rw [two_mul, Finset.sum_add_distrib, h.sum_edges_swap_eq G]

end SemiringSummation

end WeightedOrientedHypergraph

end PaperLib.Hypergraph
