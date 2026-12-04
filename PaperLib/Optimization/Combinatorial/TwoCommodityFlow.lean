/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Finset.Card

/-!
# Split-Depot Routing Graphs, Balanced Depot Partitions, and Two-Commodity Cut Calculus

Reusable graph-theoretic and polyhedral foundations for two-commodity flow vehicle and location
routing formulations on split-depot undirected graphs, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Split-depot routing graph (`Optimization.SplitDepotVertex`, `Optimization.splitDepotGraph`,
   `Optimization.splitDepotEdgeFinset`)**: canonical vertex type `D ⊕ F ⊕ D` partitioning real
   depots (`realDepot`), facilities (`facilityVertex`), and copy depots (`copyDepot`), carrying a
   `SimpleGraph (SplitDepotVertex D F)` with depot-to-facility and inter-facility edges and zero
   depot-to-depot edges.
2. **Undirected cuts and depot stars (`Optimization.facilityCut`, `Optimization.cutEdgeVal`,
   `Optimization.vertexIncWeight`, `Optimization.facilityInternalEdges`,
   `Optimization.depotStarCount`)**: explicit edge-cut, vertex incidence weight, internal edge, and
   depot-star evaluation operators over `Sym2 (SplitDepotVertex D F)`.
3. **Balanced depot partitions (`Optimization.IsBalancedDepotPartition`,
   `Optimization.elemDepotPartition`)**: partitions `(X₁, X₂)` of `D ⊕ D` selecting at most one
   copy of each depot into `X₁ ∪ X₂` with `|X₁ ∪ X₂| = |D|`, together with the elementary
   singleton-complement partition `elemDepotPartition d`.
4. **Cut-degree conservation and path constraints (`Optimization.SatisfiesPathConstraint`,
   `Optimization.IsInducedSimpleRoute`,
   `Optimization.isInducedSimpleRoute_elemPathConstraint_violated_iff`)**: conservation law
   `∑ i ∈ S, vertexIncWeight ξ (facilityVertex i) = cutEdgeVal ξ S + 2 * ∑ e ∈ E(S), ξ e` and exact
   equivalence showing that a simple induced route `(d, vs, dbar)` satisfies `dbar ≠ d` if and
   only if the elementary path constraint attached to `d` is violated.
5. **Concrete 3-depot witness (`Optimization.exists_nontrivial_elemPathConstraint_witness`)**:
   explicit `Fin 3` routing witness separating an open return-mismatching route from a closed
   return-matching route.

## Main definitions

* `Optimization.SplitDepotVertex`, `Optimization.realDepot`, `Optimization.facilityVertex`,
  `Optimization.copyDepot`: split-depot disjoint sum vertex type and constructors.
* `Optimization.splitDepotAdj`, `Optimization.splitDepotGraph`, `Optimization.splitDepotEdgeFinset`:
  adjacency predicate, `SimpleGraph` instance, and finite edge set.
* `Optimization.facilityCut`, `Optimization.cutEdgeVal`, `Optimization.vertexIncWeight`,
  `Optimization.facilityInternalEdges`: facility edge cuts, cut sums, vertex incidence weights, and
  internal facility edges.
* `Optimization.depotNode`, `Optimization.depotStarCount`, `Optimization.IsBalancedDepotPartition`,
  `Optimization.elemDepotPartition`, `Optimization.SatisfiesPathConstraint`,
  `Optimization.IsInducedSimpleRoute`: depot-star weights, balanced depot partitions, path
  constraints, and induced simple routes.

## Main results

* `Optimization.sum_vertexIncWeight_eq_cutEdgeVal_add_two_mul_internal`,
  `Optimization.cutEdgeVal_eq_sum_vertexIncWeight_sub_two_mul_internal`: cut-degree conservation
  identities over a commutative semiring and commutative ring.
* `Optimization.depotStarCount_eq_sum_real_add_sum_copy`: decomposition of `depotStarCount` into
  real-depot and copy-depot contributions.
* `Optimization.isBalancedDepotPartition_elemDepotPartition`: balancedness of
  `elemDepotPartition d` for every `d : D`.
* `Optimization.isInducedSimpleRoute_elemPathConstraint_violated_iff`: exact characterization of
  depot return mismatch (`dbar ≠ d`) via violation of the elementary path constraint.
* `Optimization.exists_nontrivial_elemPathConstraint_witness`: concrete `Fin 3` non-vacuity and
  separation witness.

## References

* R. Baldacci, E. Hadjiconstantinou, and A. Mingozzi, *An exact algorithm for the capacitated
  vehicle routing problem based on a two-commodity network flow formulation*, Operations Research
  **52** (2004), no. 5, 723–738, `doi:10.1287/opre.1040.0111`.
* M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics **271**, Springer, Cham, 2014, `doi:10.1007/978-3-319-11008-0`.
* G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  New York, 1988, `doi:10.1002/9781118627372`.

## Tags

two-commodity flow, vehicle routing, split-depot graph, path constraints, graph cut
-/

public section

open scoped Finset SimpleGraph

namespace Optimization

/-! ### 1. Split-depot routing graph and undirected cuts -/

section SplitDepotGraph

/-- Disjoint sum vertex type `D ⊕ F ⊕ D` of a split-depot routing graph, separating real depots
(`realDepot`), facilities (`facilityVertex`), and return depot copies (`copyDepot`). -/
abbrev SplitDepotVertex (D F : Type*) : Type _ := D ⊕ F ⊕ D

/-- Real depot vertex `d ∈ D` in `SplitDepotVertex D F`. -/
@[expose]
def realDepot {D F : Type*} (d : D) : SplitDepotVertex D F := Sum.inl d

/-- Facility vertex `f ∈ F` in `SplitDepotVertex D F`. -/
@[expose]
def facilityVertex {D F : Type*} (f : F) : SplitDepotVertex D F := Sum.inr (Sum.inl f)

/-- Copy (return) depot vertex `\bar{d} ∈ \bar{D}` corresponding to `d ∈ D`. -/
@[expose]
def copyDepot {D F : Type*} (d : D) : SplitDepotVertex D F := Sum.inr (Sum.inr d)

/-- Definitional unfolding of `Optimization.realDepot`. -/
theorem realDepot_def {D F : Type*} (d : D) :
    (realDepot d : SplitDepotVertex D F) = Sum.inl d := rfl

/-- Definitional unfolding of `Optimization.facilityVertex`. -/
theorem facilityVertex_def {D F : Type*} (f : F) :
    (facilityVertex f : SplitDepotVertex D F) = Sum.inr (Sum.inl f) := rfl

/-- Definitional unfolding of `Optimization.copyDepot`. -/
theorem copyDepot_def {D F : Type*} (d : D) :
    (copyDepot d : SplitDepotVertex D F) = Sum.inr (Sum.inr d) := rfl

/-- Real depot vertices are distinct from facility vertices. -/
@[simp] theorem realDepot_ne_facilityVertex {D F : Type*} (d : D) (f : F) :
    (realDepot d : SplitDepotVertex D F) ≠ facilityVertex f := by
  simp [realDepot_def, facilityVertex_def]

/-- Real depot vertices are distinct from copy depot vertices. -/
@[simp] theorem realDepot_ne_copyDepot {D F : Type*} (d₁ d₂ : D) :
    (realDepot d₁ : SplitDepotVertex D F) ≠ copyDepot d₂ := by
  simp [realDepot_def, copyDepot_def]

/-- Facility vertices are distinct from copy depot vertices. -/
@[simp] theorem facilityVertex_ne_copyDepot {D F : Type*} (f : F) (d : D) :
    (facilityVertex f : SplitDepotVertex D F) ≠ copyDepot d := by
  simp [facilityVertex_def, copyDepot_def]

/-- Injectivity of `Optimization.realDepot`. -/
theorem realDepot_injective {D F : Type*} :
    Function.Injective (realDepot : D → SplitDepotVertex D F) :=
  fun _ _ h ↦ Sum.inl.inj h

/-- Injectivity of `Optimization.facilityVertex`. -/
theorem facilityVertex_injective {D F : Type*} :
    Function.Injective (facilityVertex : F → SplitDepotVertex D F) :=
  fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)

/-- Injectivity of `Optimization.copyDepot`. -/
theorem copyDepot_injective {D F : Type*} :
    Function.Injective (copyDepot : D → SplitDepotVertex D F) :=
  fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)

/-- Symmetric adjacency predicate on `SplitDepotVertex D F`: edges exist between real depots and
facilities, between distinct facilities, and between facilities and copy depots. -/
@[expose]
def splitDepotAdj {D F : Type*} (u v : SplitDepotVertex D F) : Prop :=
  match u, v with
  | Sum.inl _, Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl _ => True
  | Sum.inr (Sum.inl f₁), Sum.inr (Sum.inl f₂) => f₁ ≠ f₂
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

/-- Definitional unfolding of `Optimization.splitDepotAdj`. -/
theorem splitDepotAdj_def {D F : Type*} (u v : SplitDepotVertex D F) :
    splitDepotAdj u v =
      match u, v with
      | Sum.inl _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inl _), Sum.inl _ => True
      | Sum.inr (Sum.inl f₁), Sum.inr (Sum.inl f₂) => f₁ ≠ f₂
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
      | _, _ => False := rfl

/-- Canonical `SimpleGraph` on `SplitDepotVertex D F` modeling the split-depot routing graph. -/
@[expose]
def splitDepotGraph (D F : Type*) : SimpleGraph (SplitDepotVertex D F) where
  Adj := splitDepotAdj
  symm := ⟨by
    rintro (d₁ | f₁ | d₁) (d₂ | f₂ | d₂) h
    · exact h
    · trivial
    · exact h
    · trivial
    · exact h.symm
    · trivial
    · exact h
    · trivial
    · exact h⟩
  loopless := ⟨by
    rintro (d | f | d) h
    · exact h
    · exact h rfl
    · exact h⟩

/-- Adjacency in `splitDepotGraph D F` coincides with `splitDepotAdj`. -/
theorem splitDepotGraph_adj_iff {D F : Type*} (u v : SplitDepotVertex D F) :
    (splitDepotGraph D F).Adj u v ↔ splitDepotAdj u v := Iff.rfl

/-- Every real depot is adjacent to every facility in `splitDepotGraph D F`. -/
@[simp]
theorem splitDepotGraph_adj_realDepot_facilityVertex {D F : Type*} (d : D) (f : F) :
    (splitDepotGraph D F).Adj (realDepot d) (facilityVertex f) := trivial

/-- Every facility is adjacent to every copy depot in `splitDepotGraph D F`. -/
@[simp]
theorem splitDepotGraph_adj_facilityVertex_copyDepot {D F : Type*} (f : F) (d : D) :
    (splitDepotGraph D F).Adj (facilityVertex f) (copyDepot d) := trivial

/-- Two facility vertices are adjacent in `splitDepotGraph D F` iff they are distinct. -/
@[simp]
theorem splitDepotGraph_adj_facilityVertex_iff {D F : Type*} {f₁ f₂ : F} :
    (splitDepotGraph D F).Adj (facilityVertex f₁) (facilityVertex f₂) ↔ f₁ ≠ f₂ := Iff.rfl

/-- No edges join two real depots in `splitDepotGraph D F`. -/
@[simp]
theorem not_splitDepotGraph_adj_realDepot_realDepot {D F : Type*} (d₁ d₂ : D) :
    ¬ (splitDepotGraph D F).Adj (realDepot d₁) (realDepot d₂) := by
  simp [splitDepotGraph_adj_iff, splitDepotAdj_def, realDepot_def]

/-- No edges join a real depot to a copy depot in `splitDepotGraph D F`. -/
@[simp]
theorem not_splitDepotGraph_adj_realDepot_copyDepot {D F : Type*} (d₁ d₂ : D) :
    ¬ (splitDepotGraph D F).Adj (realDepot d₁) (copyDepot d₂) := by
  simp [splitDepotGraph_adj_iff, splitDepotAdj_def, realDepot_def, copyDepot_def]

/-- No edges join two copy depots in `splitDepotGraph D F`. -/
@[simp]
theorem not_splitDepotGraph_adj_copyDepot_copyDepot {D F : Type*} (d₁ d₂ : D) :
    ¬ (splitDepotGraph D F).Adj (copyDepot d₁) (copyDepot d₂) := by
  simp [splitDepotGraph_adj_iff, splitDepotAdj_def, copyDepot_def]

/-- Classical `DecidableRel` instance for adjacency in `splitDepotGraph D F`. -/
noncomputable instance instDecidableRelSplitDepotGraphAdj {D F : Type*} :
    DecidableRel (splitDepotGraph D F).Adj := by
  classical exact fun u v ↦ inferInstanceAs (Decidable ((splitDepotGraph D F).Adj u v))

/-- Finite edge set of `splitDepotGraph D F` as `Finset (Sym2 (SplitDepotVertex D F))`. -/
@[expose]
noncomputable def splitDepotEdgeFinset (D F : Type*) [Fintype D] [Fintype F] :
    Finset (Sym2 (SplitDepotVertex D F)) :=
  (splitDepotGraph D F).edgeFinset

/-- Definitional unfolding of `Optimization.splitDepotEdgeFinset`. -/
theorem splitDepotEdgeFinset_def (D F : Type*) [Fintype D] [Fintype F] :
    splitDepotEdgeFinset D F = (splitDepotGraph D F).edgeFinset := rfl

/-- Membership in `splitDepotEdgeFinset D F` coincides with membership in the graph edge set. -/
@[simp, grind =]
theorem mem_splitDepotEdgeFinset_iff {D F : Type*} [Fintype D] [Fintype F]
    {e : Sym2 (SplitDepotVertex D F)} :
    e ∈ splitDepotEdgeFinset D F ↔ e ∈ (splitDepotGraph D F).edgeSet := by
  rw [splitDepotEdgeFinset_def, SimpleGraph.mem_edgeFinset]

/-- Cut of a facility subset `S : Finset F` inside `splitDepotEdgeFinset D F`: all graph edges
having one endpoint in `facilityVertex '' S` and the other outside it. -/
@[expose]
noncomputable def facilityCut {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] (S : Finset F) : Finset (Sym2 (SplitDepotVertex D F)) :=
  @Finset.filter (Sym2 (SplitDepotVertex D F)) (fun e ↦
    Sym2.lift ⟨fun u v ↦
      (u ∈ S.image facilityVertex ∧ v ∉ S.image facilityVertex) ∨
      (u ∉ S.image facilityVertex ∧ v ∈ S.image facilityVertex),
      fun _ _ ↦ propext ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩⟩ e)
    (Classical.decPred _) (splitDepotEdgeFinset D F)

/-- Definitional unfolding of `Optimization.facilityCut`. -/
theorem facilityCut_def {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] (S : Finset F) :
    facilityCut (D := D) S =
      @Finset.filter (Sym2 (SplitDepotVertex D F)) (fun e ↦
        Sym2.lift ⟨fun u v ↦
          (u ∈ S.image facilityVertex ∧ v ∉ S.image facilityVertex) ∨
          (u ∉ S.image facilityVertex ∧ v ∈ S.image facilityVertex),
          fun _ _ ↦ propext ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩⟩ e)
        (Classical.decPred _) (splitDepotEdgeFinset D F) := rfl

/-- Characterization of edges `s(u, v)` belonging to `facilityCut S`. -/
@[simp, grind =]
theorem mem_facilityCut_mk_iff {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] {S : Finset F} {u v : SplitDepotVertex D F} :
    s(u, v) ∈ facilityCut (D := D) S ↔
      (splitDepotGraph D F).Adj u v ∧
        ((u ∈ S.image facilityVertex ∧ v ∉ S.image facilityVertex) ∨
         (u ∉ S.image facilityVertex ∧ v ∈ S.image facilityVertex)) := by
  rw [facilityCut_def]
  simp only [Finset.mem_filter, mem_splitDepotEdgeFinset_iff, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk]

/-- Sum of edge selector weights `ξ : Sym2 (SplitDepotVertex D F) → R` across `facilityCut S`. -/
@[expose]
noncomputable def cutEdgeVal {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (S : Finset F) : R :=
  ∑ e ∈ facilityCut (D := D) S, ξ e

/-- Definitional unfolding of `Optimization.cutEdgeVal`. -/
theorem cutEdgeVal_def {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (S : Finset F) :
    cutEdgeVal ξ S = ∑ e ∈ facilityCut (D := D) S, ξ e := rfl

/-- Total incident weight of edges in `splitDepotGraph D F` at vertex `u`. -/
@[expose]
noncomputable def vertexIncWeight {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (u : SplitDepotVertex D F) : R :=
  ∑ e ∈ (splitDepotEdgeFinset D F).filter (fun e ↦ u ∈ e), ξ e

/-- Definitional unfolding of `Optimization.vertexIncWeight`. -/
theorem vertexIncWeight_def {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (u : SplitDepotVertex D F) :
    vertexIncWeight ξ u = ∑ e ∈ (splitDepotEdgeFinset D F).filter (fun e ↦ u ∈ e), ξ e := rfl

/-- Internal edges of `splitDepotGraph D F` with both endpoints in `S.image facilityVertex`. -/
@[expose]
noncomputable def facilityInternalEdges {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] (S : Finset F) : Finset (Sym2 (SplitDepotVertex D F)) :=
  @Finset.filter (Sym2 (SplitDepotVertex D F)) (fun e ↦
    Sym2.lift ⟨fun u v ↦ u ∈ S.image facilityVertex ∧ v ∈ S.image facilityVertex,
      fun _ _ ↦ propext and_comm⟩ e) (Classical.decPred _) (splitDepotEdgeFinset D F)

/-- Definitional unfolding of `Optimization.facilityInternalEdges`. -/
theorem facilityInternalEdges_def {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] (S : Finset F) :
    facilityInternalEdges (D := D) S =
      @Finset.filter (Sym2 (SplitDepotVertex D F)) (fun e ↦
        Sym2.lift ⟨fun u v ↦ u ∈ S.image facilityVertex ∧ v ∈ S.image facilityVertex,
          fun _ _ ↦ propext and_comm⟩ e) (Classical.decPred _) (splitDepotEdgeFinset D F) := rfl

/-- Characterization of edges `s(u, v)` belonging to `facilityInternalEdges S`. -/
@[simp, grind =]
theorem mem_facilityInternalEdges_mk_iff {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] {S : Finset F} {u v : SplitDepotVertex D F} :
    s(u, v) ∈ facilityInternalEdges (D := D) S ↔
      (splitDepotGraph D F).Adj u v ∧ u ∈ S.image facilityVertex ∧ v ∈ S.image facilityVertex := by
  rw [facilityInternalEdges_def]
  simp only [Finset.mem_filter, mem_splitDepotEdgeFinset_iff, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk]

private lemma filter_mem_sym2_facilityVertex {D F : Type*} [DecidableEq D] [DecidableEq F]
    (S : Finset F) (u v : SplitDepotVertex D F) :
    (S.image facilityVertex).filter (fun w ↦ w ∈ s(u, v)) =
      (if u ∈ S.image facilityVertex then {u} else ∅) ∪
      (if v ∈ S.image facilityVertex then {v} else ∅) := by
  ext w
  simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
  by_cases hu : u ∈ S.image facilityVertex <;> by_cases hv : v ∈ S.image facilityVertex
  · simp only [hu, ↓reduceIte, hv, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
  · simp only [hu, ↓reduceIte, hv, Finset.mem_singleton, Finset.notMem_empty, or_false]
    exact ⟨fun ⟨hw, h⟩ ↦ h.resolve_right (fun hweq ↦ hv (hweq ▸ hw)),
      fun h ↦ ⟨h ▸ hu, Or.inl h⟩⟩
  · simp only [hu, hv, ↓reduceIte, Finset.notMem_empty, Finset.mem_singleton, false_or]
    exact ⟨fun ⟨hw, h⟩ ↦ h.resolve_left (fun hweq ↦ hu (hweq ▸ hw)),
      fun h ↦ ⟨h ▸ hv, Or.inr h⟩⟩
  · simp only [hu, hv, ↓reduceIte, Finset.notMem_empty, or_self, iff_false, not_and]
    rintro hw (rfl | rfl)
    · exact hu hw
    · exact hv hw

private lemma sum_facilityEndpoints_eq_cut_add_two_mul_internal {D F R : Type*}
    [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F] [CommSemiring R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (S : Finset F)
    {e : Sym2 (SplitDepotVertex D F)} (he : e ∈ splitDepotEdgeFinset D F) :
    (∑ _u ∈ (S.image facilityVertex).filter (fun u ↦ u ∈ e), ξ e) =
      (if e ∈ facilityCut (D := D) S then ξ e else 0) +
      2 * (if e ∈ facilityInternalEdges (D := D) S then ξ e else 0) := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have hadj : (splitDepotGraph D F).Adj u v := mem_splitDepotEdgeFinset_iff.mp he
  have huv : u ≠ v := (splitDepotGraph D F).ne_of_adj hadj
  have hcut_iff : s(u, v) ∈ facilityCut (D := D) S ↔
      (u ∈ S.image facilityVertex ∧ v ∉ S.image facilityVertex) ∨
      (u ∉ S.image facilityVertex ∧ v ∈ S.image facilityVertex) := by
    rw [mem_facilityCut_mk_iff]; exact and_iff_right hadj
  have hint_iff : s(u, v) ∈ facilityInternalEdges (D := D) S ↔
      u ∈ S.image facilityVertex ∧ v ∈ S.image facilityVertex := by
    rw [mem_facilityInternalEdges_mk_iff]; exact and_iff_right hadj
  rw [filter_mem_sym2_facilityVertex]
  by_cases hu : u ∈ S.image facilityVertex <;> by_cases hv : v ∈ S.image facilityVertex
  · have hc : s(u, v) ∉ facilityCut (D := D) S := by rw [hcut_iff]; tauto
    have hi : s(u, v) ∈ facilityInternalEdges (D := D) S := hint_iff.mpr ⟨hu, hv⟩
    simp [hu, hv, hc, hi, Finset.sum_pair huv, two_mul]
  · have hc : s(u, v) ∈ facilityCut (D := D) S := hcut_iff.mpr (Or.inl ⟨hu, hv⟩)
    have hi : s(u, v) ∉ facilityInternalEdges (D := D) S := by rw [hint_iff]; tauto
    simp [hu, hv, hc, hi]
  · have hc : s(u, v) ∈ facilityCut (D := D) S := hcut_iff.mpr (Or.inr ⟨hu, hv⟩)
    have hi : s(u, v) ∉ facilityInternalEdges (D := D) S := by rw [hint_iff]; tauto
    simp [hu, hv, hc, hi]
  · have hc : s(u, v) ∉ facilityCut (D := D) S := by rw [hcut_iff]; tauto
    have hi : s(u, v) ∉ facilityInternalEdges (D := D) S := by rw [hint_iff]; tauto
    simp [hu, hv, hc, hi]

/-- Cut-degree conservation on `splitDepotGraph D F`: for any `S : Finset F`, summing
`vertexIncWeight ξ (facilityVertex i)` over `i ∈ S` equals `cutEdgeVal ξ S` plus twice the sum
of weights on internal edges of `S`. -/
theorem sum_vertexIncWeight_eq_cutEdgeVal_add_two_mul_internal {D F R : Type*}
    [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F] [CommSemiring R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (S : Finset F) :
    (∑ i ∈ S, vertexIncWeight ξ (facilityVertex i)) =
      cutEdgeVal ξ S + 2 * ∑ e ∈ facilityInternalEdges (D := D) S, ξ e := by
  classical
  -- Step 1: reindex the facility sum over `S.image facilityVertex` and swap summation order.
  have hS : (∑ i ∈ S, vertexIncWeight ξ (facilityVertex i)) =
      ∑ u ∈ S.image facilityVertex, vertexIncWeight ξ u := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact facilityVertex_injective hab
  have hinc :
      ∑ u ∈ S.image facilityVertex, vertexIncWeight ξ u =
        ∑ e ∈ splitDepotEdgeFinset D F,
          ∑ _u ∈ (S.image facilityVertex).filter (fun u ↦ u ∈ e), ξ e := by
    simp only [vertexIncWeight_def, Finset.sum_filter]
    exact Finset.sum_comm
  -- Step 2: rewrite both `cutEdgeVal` and internal edge sums as filtered sums over all edges.
  have hcut_sum :
      ∑ e ∈ facilityCut (D := D) S, ξ e =
        ∑ e ∈ splitDepotEdgeFinset D F, if e ∈ facilityCut (D := D) S then ξ e else 0 := by
    rw [facilityCut_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp [he]
  have hint_sum :
      ∑ e ∈ facilityInternalEdges (D := D) S, ξ e =
        ∑ e ∈ splitDepotEdgeFinset D F,
          if e ∈ facilityInternalEdges (D := D) S then ξ e else 0 := by
    rw [facilityInternalEdges_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp [he]
  -- Step 3: match each edge's endpoint multiplicity against the cut/internal indicator identity.
  rw [hS, cutEdgeVal_def, hinc, hcut_sum, hint_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ he ↦
    sum_facilityEndpoints_eq_cut_add_two_mul_internal ξ S he

/-- Cut-degree conservation formula solving for `cutEdgeVal ξ S` over a commutative ring `R`. -/
theorem cutEdgeVal_eq_sum_vertexIncWeight_sub_two_mul_internal {D F R : Type*}
    [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F] [CommRing R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (S : Finset F) :
    cutEdgeVal ξ S = (∑ i ∈ S, vertexIncWeight ξ (facilityVertex i)) -
      2 * ∑ e ∈ facilityInternalEdges (D := D) S, ξ e := by
  have h := sum_vertexIncWeight_eq_cutEdgeVal_add_two_mul_internal ξ S
  exact eq_sub_of_add_eq h.symm

end SplitDepotGraph

/-! ### 2. Balanced depot partitions and path constraints -/

section DepotPartitions

/-- Depot subset index `D ⊕ D` representing `D ∪ \bar{D}`, mapping `Sum.inl d` to `realDepot d`
and `Sum.inr d` to `copyDepot d`. -/
@[expose]
def depotNode {D F : Type*} : D ⊕ D → SplitDepotVertex D F
  | Sum.inl d => realDepot d
  | Sum.inr d => copyDepot d

/-- Evaluating `depotNode` on a real-depot index `Sum.inl d` gives `realDepot d`. -/
@[simp] theorem depotNode_inl {D F : Type*} (d : D) :
    (depotNode (Sum.inl d) : SplitDepotVertex D F) = realDepot d := rfl

/-- Evaluating `depotNode` on a copy-depot index `Sum.inr d` gives `copyDepot d`. -/
@[simp] theorem depotNode_inr {D F : Type*} (d : D) :
    (depotNode (Sum.inr d) : SplitDepotVertex D F) = copyDepot d := rfl

/-- Injectivity of `Optimization.depotNode`. -/
theorem depotNode_injective {D F : Type*} :
    Function.Injective (depotNode : D ⊕ D → SplitDepotVertex D F) := by
  rintro (d₁ | d₁) (d₂ | d₂) h
  · exact congrArg Sum.inl (realDepot_injective h)
  · exact absurd h (realDepot_ne_copyDepot d₁ d₂)
  · exact absurd h.symm (realDepot_ne_copyDepot d₂ d₁)
  · exact congrArg Sum.inr (copyDepot_injective h)

/-- Depot-star selection count `ξ({i} : X)` summing edge selector weights between facility
`facilityVertex i` and all real or copy depots in `X : Finset (D ⊕ D)`. -/
@[expose]
def depotStarCount {D F R : Type*} [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (i : F) (X : Finset (D ⊕ D)) : R :=
  ∑ x ∈ X, ξ s(facilityVertex i, depotNode x)

/-- Definitional unfolding of `Optimization.depotStarCount`. -/
theorem depotStarCount_def {D F R : Type*} [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (i : F) (X : Finset (D ⊕ D)) :
    depotStarCount ξ i X = ∑ x ∈ X, ξ s(facilityVertex i, depotNode x) := rfl

/-- Splitting `depotStarCount` into real depots `Sum.inl` and copy depots `Sum.inr`. -/
theorem depotStarCount_eq_sum_real_add_sum_copy {D F R : Type*} [AddCommMonoid R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (i : F) (X : Finset (D ⊕ D)) :
    depotStarCount ξ i X =
      (∑ x ∈ X.filter (fun x ↦ x.isLeft), ξ s(facilityVertex i, depotNode x)) +
      (∑ x ∈ X.filter (fun x ↦ x.isRight), ξ s(facilityVertex i, depotNode x)) := by
  rw [depotStarCount_def, ← Finset.sum_filter_add_sum_filter_not X (fun x ↦ x.isLeft)]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext (d | d) <;> simp

/-- Balanced depot partition `(X₁, X₂) ∈ J` of `D ∪ \bar{D}`: disjoint subsets of `D ⊕ D`
whose union has cardinality `|D|` and excludes both `d` and `\bar{d}` from simultaneously appearing
in `X₁ ∪ X₂`. -/
@[expose]
def IsBalancedDepotPartition {D : Type*} [Fintype D] [DecidableEq D]
    (X₁ X₂ : Finset (D ⊕ D)) : Prop :=
  Disjoint X₁ X₂ ∧
  (∀ d : D, Sum.inl d ∈ X₁ → Sum.inr d ∉ X₁ ∪ X₂) ∧
  (∀ d : D, Sum.inr d ∈ X₁ → Sum.inl d ∉ X₁ ∪ X₂) ∧
  (∀ d : D, Sum.inl d ∈ X₂ → Sum.inr d ∉ X₁ ∪ X₂) ∧
  (∀ d : D, Sum.inr d ∈ X₂ → Sum.inl d ∉ X₁ ∪ X₂) ∧
  (X₁ ∪ X₂).card = Fintype.card D

/-- Definitional unfolding of `Optimization.IsBalancedDepotPartition`. -/
theorem isBalancedDepotPartition_def {D : Type*} [Fintype D] [DecidableEq D]
    (X₁ X₂ : Finset (D ⊕ D)) :
    IsBalancedDepotPartition X₁ X₂ =
      (Disjoint X₁ X₂ ∧
      (∀ d : D, Sum.inl d ∈ X₁ → Sum.inr d ∉ X₁ ∪ X₂) ∧
      (∀ d : D, Sum.inr d ∈ X₁ → Sum.inl d ∉ X₁ ∪ X₂) ∧
      (∀ d : D, Sum.inl d ∈ X₂ → Sum.inr d ∉ X₁ ∪ X₂) ∧
      (∀ d : D, Sum.inr d ∈ X₂ → Sum.inl d ∉ X₁ ∪ X₂) ∧
      (X₁ ∪ X₂).card = Fintype.card D) := rfl

/-- Equivalence form of `Optimization.IsBalancedDepotPartition`. -/
@[simp, grind =]
theorem isBalancedDepotPartition_iff {D : Type*} [Fintype D] [DecidableEq D]
    {X₁ X₂ : Finset (D ⊕ D)} :
    IsBalancedDepotPartition X₁ X₂ ↔
      Disjoint X₁ X₂ ∧
      (∀ d : D, Sum.inl d ∈ X₁ → Sum.inr d ∉ X₁ ∪ X₂) ∧
      (∀ d : D, Sum.inr d ∈ X₁ → Sum.inl d ∉ X₁ ∪ X₂) ∧
      (∀ d : D, Sum.inl d ∈ X₂ → Sum.inr d ∉ X₁ ∪ X₂) ∧
      (∀ d : D, Sum.inr d ∈ X₂ → Sum.inl d ∉ X₁ ∪ X₂) ∧
      (X₁ ∪ X₂).card = Fintype.card D := Iff.rfl

/-- Elementary depot partition `(X₁, X₂) = ({real d}, copy '' (Finset.univ.erase d))` attached
to a starting depot `d : D`. -/
@[expose]
noncomputable def elemDepotPartition {D : Type*} [Fintype D] [DecidableEq D] (d : D) :
    Finset (D ⊕ D) × Finset (D ⊕ D) :=
  ({Sum.inl d}, (Finset.univ.erase d).image Sum.inr)

/-- Definitional unfolding of `Optimization.elemDepotPartition`. -/
theorem elemDepotPartition_def {D : Type*} [Fintype D] [DecidableEq D] (d : D) :
    elemDepotPartition d = ({Sum.inl d}, (Finset.univ.erase d).image Sum.inr) := rfl

/-- Membership characterization for the first component `(elemDepotPartition d).1`. -/
@[simp, grind =]
theorem mem_elemDepotPartition_fst {D : Type*} [Fintype D] [DecidableEq D] {d : D}
    {x : D ⊕ D} : x ∈ (elemDepotPartition d).1 ↔ x = Sum.inl d := by
  simp [elemDepotPartition_def]

/-- Membership characterization for the second component `(elemDepotPartition d).2`. -/
@[simp, grind =]
theorem mem_elemDepotPartition_snd {D : Type*} [Fintype D] [DecidableEq D] {d : D}
    {x : D ⊕ D} : x ∈ (elemDepotPartition d).2 ↔ ∃ d' ≠ d, x = Sum.inr d' := by
  simp only [elemDepotPartition_def, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true]
  exact ⟨fun ⟨d', hd', hx⟩ ↦ ⟨d', hd', hx.symm⟩, fun ⟨d', hd', hx⟩ ↦ ⟨d', hd', hx.symm⟩⟩

private lemma disjoint_elemDepotPartition {D : Type*} [Fintype D] [DecidableEq D] (d : D) :
    Disjoint (elemDepotPartition d).1 (elemDepotPartition d).2 := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_elemDepotPartition_fst] at hx₁
  obtain ⟨_, _, hx'⟩ := mem_elemDepotPartition_snd.mp hx₂
  exact absurd (hx₁.symm.trans hx') (by simp)

/-- For every depot `d : D`, `elemDepotPartition d` is a balanced depot partition in `J`. -/
theorem isBalancedDepotPartition_elemDepotPartition {D : Type*} [Fintype D] [DecidableEq D]
    (d : D) : IsBalancedDepotPartition (elemDepotPartition d).1 (elemDepotPartition d).2 := by
  have hdisj := disjoint_elemDepotPartition d
  refine ⟨hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · intro d₀ hd₀ hmem
    rw [mem_elemDepotPartition_fst] at hd₀
    obtain rfl := Sum.inl.inj hd₀
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [mem_elemDepotPartition_fst] at h1; exact absurd h1 (by simp)
    · obtain ⟨d', hd', h'⟩ := mem_elemDepotPartition_snd.mp h2
      exact hd' (Sum.inr.inj h').symm
  · intro d₀ hd₀
    rw [mem_elemDepotPartition_fst] at hd₀
    exact absurd hd₀ (by simp)
  · intro d₀ hd₀
    obtain ⟨_, _, h'⟩ := mem_elemDepotPartition_snd.mp hd₀
    exact absurd h' (by simp)
  · intro d₀ hd₀ hmem
    obtain ⟨d', hd', h'⟩ := mem_elemDepotPartition_snd.mp hd₀
    obtain rfl := Sum.inr.inj h'
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [mem_elemDepotPartition_fst] at h1
      exact hd' (Sum.inl.inj h1)
    · obtain ⟨_, _, h''⟩ := mem_elemDepotPartition_snd.mp h2
      exact absurd h'' (by simp)
  · rw [Finset.card_union_of_disjoint hdisj, elemDepotPartition_def, Finset.card_singleton,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ]
    have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨d⟩
    omega

/-- Path constraint at `(S, i, j, X₁, X₂)`: `ξ(δ(S)) ≥ 2 * (ξ({i} : X₁) + ξ({j} : X₂))`. -/
@[expose]
def SatisfiesPathConstraint {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R] [Mul R] [OfNat R 2] [LE R]
    (ξ : Sym2 (SplitDepotVertex D F) → R)
    (S : Finset F) (i j : F) (X₁ X₂ : Finset (D ⊕ D)) : Prop :=
  2 * (depotStarCount ξ i X₁ + depotStarCount ξ j X₂) ≤ cutEdgeVal ξ S

/-- Definitional unfolding of `Optimization.SatisfiesPathConstraint`. -/
theorem satisfiesPathConstraint_def {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R] [Mul R] [OfNat R 2] [LE R]
    (ξ : Sym2 (SplitDepotVertex D F) → R)
    (S : Finset F) (i j : F) (X₁ X₂ : Finset (D ⊕ D)) :
    SatisfiesPathConstraint ξ S i j X₁ X₂ =
      (2 * (depotStarCount ξ i X₁ + depotStarCount ξ j X₂) ≤ cutEdgeVal ξ S) := rfl

/-- Equivalence form of `Optimization.SatisfiesPathConstraint`. -/
@[simp, grind =]
theorem satisfiesPathConstraint_iff {D F R : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] [AddCommMonoid R] [Mul R] [OfNat R 2] [LE R]
    {ξ : Sym2 (SplitDepotVertex D F) → R}
    {S : Finset F} {i j : F} {X₁ X₂ : Finset (D ⊕ D)} :
    SatisfiesPathConstraint ξ S i j X₁ X₂ ↔
      2 * (depotStarCount ξ i X₁ + depotStarCount ξ j X₂) ≤ cutEdgeVal ξ S := Iff.rfl

end DepotPartitions

/-! ### 3. Induced simple routes and elementary path constraint reduction -/

section ElementaryPathConstraint

private lemma realDepot_facility_not_mem_tail_zipWith {D F : Type*}
    {d dbar : D} (x : F) (m : List F) (y : F) :
    s(realDepot d, facilityVertex x) ∉
      (facilityVertex y :: (m.map facilityVertex ++ [copyDepot dbar])).zipWith
        (fun a b ↦ s(a, b)) (m.map facilityVertex ++ [copyDepot dbar]) := by
  induction m generalizing y with
  | nil => simp
  | cons z ms ih =>
    simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.mem_cons, not_or]
    exact ⟨by simp, ih z⟩

private lemma zipWith_sym2_route_mem_iff_of_chain {D F : Type*}
    {d dbar : D} {vs : List F} (hvs : vs ≠ []) :
    let nodes : List (SplitDepotVertex D F) :=
      [realDepot d] ++ vs.map facilityVertex ++ [copyDepot dbar]
    ∀ {e : Sym2 (SplitDepotVertex D F)},
      e ∈ nodes.zipWith (fun a b ↦ s(a, b)) nodes.tail ↔
        e = s(realDepot d, facilityVertex (vs.head hvs)) ∨
        e = s(facilityVertex (vs.getLast hvs), copyDepot dbar) ∨
        ∃ (k : ℕ) (hk : k + 1 < vs.length),
          e = s(facilityVertex vs[k], facilityVertex vs[k + 1]) := by
  intro nodes e
  cases vs with
  | nil => exact absurd rfl hvs
  | cons v₀ tail =>
    have hnodes : nodes = realDepot d :: facilityVertex v₀ ::
        (tail.map facilityVertex ++ [copyDepot dbar]) := by
      simp [nodes]
    rw [hnodes]
    clear hnodes nodes
    induction tail generalizing v₀ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.zipWith_cons_cons, List.tail_cons,
        List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false,
        List.head_cons, List.getLast_singleton, List.length_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | ⟨k, hk, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
    | cons v₁ rest ih =>
      have hne : v₁ :: rest ≠ [] := List.cons_ne_nil v₁ rest
      simp only [List.map_cons, List.cons_append, List.tail_cons, List.zipWith_cons_cons,
        List.mem_cons, List.head_cons, List.getLast_cons hne, List.length_cons] at ih ⊢
      constructor
      · rintro (rfl | hmem)
        · exact Or.inl rfl
        · rcases hmem with rfl | htail
          · exact Or.inr (Or.inr ⟨0, by simp, rfl⟩)
          · have hsub :
                e = s(realDepot d, facilityVertex v₁) ∨
                e ∈ (facilityVertex v₁ :: (rest.map facilityVertex ++ [copyDepot dbar])).zipWith
                  (fun a b ↦ s(a, b)) (rest.map facilityVertex ++ [copyDepot dbar]) := Or.inr htail
            rcases (ih v₁ hne).mp hsub with hhead | hlast | ⟨k, hk, heq⟩
            · exfalso
              exact realDepot_facility_not_mem_tail_zipWith v₁ rest v₁ (hhead ▸ htail)
            · exact Or.inr (Or.inl hlast)
            · exact Or.inr (Or.inr ⟨k + 1, by omega, by simpa using heq⟩)
      · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
        · exact Or.inl rfl
        · right; right
          have hlast_in := (ih v₁ hne).mpr (Or.inr (Or.inl rfl))
          rcases hlast_in with hbad | hok
          · exfalso
            rw [Sym2.eq_iff] at hbad
            rcases hbad with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1.symm (realDepot_ne_facilityVertex _ _)
            · exact absurd h2.symm (realDepot_ne_copyDepot _ _)
          · exact hok
        · cases k with
          | zero => exact Or.inr (Or.inl rfl)
          | succ m =>
            right; right
            have hm1 : m + 1 < (v₁ :: rest).length := by
              rw [List.length_cons]
              exact Nat.succ_lt_succ_iff.mp hk
            have hsub := (ih v₁ hne).mpr (Or.inr (Or.inr ⟨m, hm1, rfl⟩))
            rcases hsub with hbad | hok
            · exfalso
              rw [Sym2.eq_iff] at hbad
              rcases hbad with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm (realDepot_ne_facilityVertex _ _)
              · exact absurd h2.symm (realDepot_ne_facilityVertex _ _)
            · exact hok

/-- A binary edge selection `ξ : Sym2 (SplitDepotVertex D F) → R` induces a simple route
`(d, vs, dbar)` of nonempty distinct facilities `vs : List F` (`vs ≠ []`, `vs.Nodup`) when the
selected edges of `ξ` incident to `{facilityVertex v | v ∈ vs}` are precisely the chain edges
along `[realDepot d] ++ vs.map facilityVertex ++ [copyDepot dbar]` and all other edges incident to
`vs` carry weight `0`. -/
@[expose]
def IsInducedSimpleRoute {D F R : Type*} [Fintype D] [Fintype F] [Zero R] [One R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (d : D) (vs : List F) (dbar : D) : Prop :=
  vs ≠ [] ∧ vs.Nodup ∧
  (∀ e : Sym2 (SplitDepotVertex D F), ξ e = 0 ∨ ξ e = 1) ∧
  (∀ e ∈ splitDepotEdgeFinset D F,
    (∃ v ∈ vs, facilityVertex v ∈ e) →
      (ξ e = 1 ↔
        e ∈ ([realDepot d] ++ vs.map facilityVertex ++ [copyDepot dbar]).zipWith
          (fun a b ↦ s(a, b))
          (([realDepot d] ++ vs.map facilityVertex ++ [copyDepot dbar]).tail)))

/-- Definitional unfolding of `Optimization.IsInducedSimpleRoute`. -/
theorem isInducedSimpleRoute_def {D F R : Type*} [Fintype D] [Fintype F] [Zero R] [One R]
    (ξ : Sym2 (SplitDepotVertex D F) → R) (d : D) (vs : List F) (dbar : D) :
    IsInducedSimpleRoute ξ d vs dbar =
      (vs ≠ [] ∧ vs.Nodup ∧
      (∀ e : Sym2 (SplitDepotVertex D F), ξ e = 0 ∨ ξ e = 1) ∧
      (∀ e ∈ splitDepotEdgeFinset D F,
        (∃ v ∈ vs, facilityVertex v ∈ e) →
          (ξ e = 1 ↔
            e ∈ ([realDepot d] ++ vs.map facilityVertex ++ [copyDepot dbar]).zipWith
              (fun a b ↦ s(a, b))
              (([realDepot d] ++ vs.map facilityVertex ++ [copyDepot dbar]).tail)))) := rfl

private lemma route_head_edge_eq_one {D F R : Type*} [Fintype D] [Fintype F] [Zero R] [One R]
    {ξ : Sym2 (SplitDepotVertex D F) → R} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar) :
    ξ s(realDepot d, facilityVertex (vs.head hR.1)) = 1 := by
  have hadj : s(realDepot d, facilityVertex (vs.head hR.1)) ∈ splitDepotEdgeFinset D F := by
    rw [mem_splitDepotEdgeFinset_iff, SimpleGraph.mem_edgeSet]
    exact splitDepotGraph_adj_realDepot_facilityVertex d (vs.head hR.1)
  exact (hR.2.2.2 _ hadj ⟨vs.head hR.1, List.head_mem hR.1, by simp⟩).mpr
    ((zipWith_sym2_route_mem_iff_of_chain hR.1).mpr (Or.inl rfl))

private lemma route_last_edge_eq_one {D F R : Type*} [Fintype D] [Fintype F] [Zero R] [One R]
    {ξ : Sym2 (SplitDepotVertex D F) → R} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar) :
    ξ s(facilityVertex (vs.getLast hR.1), copyDepot dbar) = 1 := by
  have hadj : s(facilityVertex (vs.getLast hR.1), copyDepot dbar) ∈
      splitDepotEdgeFinset D F := by
    rw [mem_splitDepotEdgeFinset_iff, SimpleGraph.mem_edgeSet]
    exact splitDepotGraph_adj_facilityVertex_copyDepot (vs.getLast hR.1) dbar
  exact (hR.2.2.2 _ hadj ⟨vs.getLast hR.1, List.getLast_mem hR.1, by simp⟩).mpr
    ((zipWith_sym2_route_mem_iff_of_chain hR.1).mpr (Or.inr (Or.inl rfl)))

private lemma depotStarCount_elem_fst_of_isInducedSimpleRoute {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D]
    {ξ : Sym2 (SplitDepotVertex D F) → ℝ} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar) :
    depotStarCount ξ (vs.head hR.1) (elemDepotPartition d).1 = 1 := by
  classical
  rw [depotStarCount_def, elemDepotPartition_def, Finset.sum_singleton, depotNode_inl,
    Sym2.eq_swap, route_head_edge_eq_one hR]

private lemma depotStarCount_elem_snd_of_isInducedSimpleRoute {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D]
    {ξ : Sym2 (SplitDepotVertex D F) → ℝ} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar) :
    depotStarCount ξ (vs.getLast hR.1) (elemDepotPartition d).2 =
      if dbar = d then 0 else 1 := by
  classical
  have hlast_mem : vs.getLast hR.1 ∈ vs := List.getLast_mem hR.1
  rw [depotStarCount_def, elemDepotPartition_def,
    Finset.sum_image (fun a _ b _ hab ↦ Sum.inr.inj hab)]
  have hval : ∀ x : D, x ∈ Finset.univ.erase d →
      ξ s(facilityVertex (vs.getLast hR.1), depotNode (Sum.inr x)) =
        if x = dbar then 1 else 0 := by
    intro x _
    have hadj : s(facilityVertex (vs.getLast hR.1), copyDepot x) ∈
        splitDepotEdgeFinset D F := by
      rw [mem_splitDepotEdgeFinset_iff, SimpleGraph.mem_edgeSet]
      exact splitDepotGraph_adj_facilityVertex_copyDepot (vs.getLast hR.1) x
    have hiff := hR.2.2.2 _ hadj ⟨vs.getLast hR.1, hlast_mem, by simp⟩
    rw [zipWith_sym2_route_mem_iff_of_chain hR.1] at hiff
    rw [depotNode_inr]
    split_ifs with hxd
    · subst hxd
      exact hiff.mpr (Or.inr (Or.inl rfl))
    · have hnot1 : ξ s(facilityVertex (vs.getLast hR.1), copyDepot x) ≠ 1 := by
        intro heq1
        rcases hiff.mp heq1 with hbad1 | hlast | ⟨k, hk, hbad2⟩
        · rw [Sym2.eq_iff] at hbad1
          rcases hbad1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1.symm (realDepot_ne_facilityVertex _ _)
          · exact absurd h2 (realDepot_ne_copyDepot _ _).symm
        · rw [Sym2.eq_iff] at hlast
          rcases hlast with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hxd (copyDepot_injective h2)
          · exact absurd h1 (facilityVertex_ne_copyDepot _ _)
        · rw [Sym2.eq_iff] at hbad2
          rcases hbad2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            exact absurd h2.symm (facilityVertex_ne_copyDepot _ x)
      rcases hR.2.2.1 s(facilityVertex (vs.getLast hR.1), copyDepot x) with h0 | h1
      · exact h0
      · exact absurd h1 hnot1
  rw [Finset.sum_congr rfl fun x hx ↦ hval x hx]
  by_cases hdb : dbar = d
  · subst hdb
    simp only [↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hxd : x ≠ dbar := (Finset.mem_erase.mp hx).1
      simp [hxd]
  · simp only [hdb, ↓reduceIte]
    have hmem : dbar ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨hdb, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single dbar]
    · simp
    · intro x _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot

private lemma cut_chain_mem_of_endpoint_in_vs {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F]
    {ξ : Sym2 (SplitDepotVertex D F) → ℝ} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar)
    {u v : SplitDepotVertex D F}
    (hadj : (splitDepotGraph D F).Adj u v)
    (hξ1 : ξ s(u, v) = 1)
    {f : F} (hf : f ∈ vs) (hfp : f ∈ vs → facilityVertex f ∈ s(u, v))
    (hdiff : u ∉ vs.toFinset.image facilityVertex ∨ v ∉ vs.toFinset.image facilityVertex) :
    s(u, v) = s(realDepot d, facilityVertex (vs.head hR.1)) ∨
    s(u, v) = s(facilityVertex (vs.getLast hR.1), copyDepot dbar) := by
  have he_mem : s(u, v) ∈ splitDepotEdgeFinset D F := by
    rw [mem_splitDepotEdgeFinset_iff, SimpleGraph.mem_edgeSet]; exact hadj
  have hchain := (hR.2.2.2 s(u, v) he_mem ⟨f, hf, hfp hf⟩).mp hξ1
  rw [zipWith_sym2_route_mem_iff_of_chain hR.1] at hchain
  rcases hchain with h1 | h2 | ⟨k, hk, h3⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso
    rw [Sym2.eq_iff] at h3
    have hu : u ∈ vs.toFinset.image facilityVertex := by
      rcases h3 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.mem_image_of_mem _
          (List.mem_toFinset.mpr (List.getElem_mem (Nat.lt_of_succ_lt hk)))
      · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem hk))
    have hv : v ∈ vs.toFinset.image facilityVertex := by
      rcases h3 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem hk))
      · exact Finset.mem_image_of_mem _
          (List.mem_toFinset.mpr (List.getElem_mem (Nat.lt_of_succ_lt hk)))
    rcases hdiff with hnu | hnv
    · exact hnu hu
    · exact hnv hv

private lemma mem_edges_cut_of_isInducedSimpleRoute {D F : Type*} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F]
    {ξ : Sym2 (SplitDepotVertex D F) → ℝ} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar) :
    cutEdgeVal ξ vs.toFinset = 2 := by
  classical
  let S : Finset F := vs.toFinset
  -- Step 1: characterize the unit-weight cut edges as the entry and exit edges.
  have hcut_edges : (facilityCut (D := D) S).filter (fun e ↦ ξ e = 1) =
      {s(realDepot d, facilityVertex (vs.head hR.1)),
       s(facilityVertex (vs.getLast hR.1), copyDepot dbar)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he_cut, hξ1⟩
      induction e using Sym2.ind with | _ u v =>
      rw [mem_facilityCut_mk_iff] at he_cut
      rcases he_cut with ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · obtain ⟨f, hf, hfu⟩ := Finset.mem_image.mp hu
        exact cut_chain_mem_of_endpoint_in_vs hR hadj hξ1 (List.mem_toFinset.mp hf)
          (fun _ ↦ by rw [hfu]; simp) (Or.inr hv)
      · obtain ⟨f, hf, hfv⟩ := Finset.mem_image.mp hv
        exact cut_chain_mem_of_endpoint_in_vs hR hadj hξ1 (List.mem_toFinset.mp hf)
          (fun _ ↦ by rw [hfv]; simp) (Or.inl hu)
    · rintro (rfl | rfl)
      · refine ⟨mem_facilityCut_mk_iff.mpr ⟨splitDepotGraph_adj_realDepot_facilityVertex _ _,
          Or.inr ⟨?_, ?_⟩⟩, route_head_edge_eq_one hR⟩
        · simp only [Finset.mem_image]; rintro ⟨f, _, h⟩
          exact absurd h (realDepot_ne_facilityVertex d f).symm
        · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.head_mem hR.1))
      · refine ⟨mem_facilityCut_mk_iff.mpr ⟨splitDepotGraph_adj_facilityVertex_copyDepot _ _,
          Or.inl ⟨?_, ?_⟩⟩, route_last_edge_eq_one hR⟩
        · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getLast_mem hR.1))
        · simp only [Finset.mem_image]; rintro ⟨f, _, h⟩
          exact absurd h (facilityVertex_ne_copyDepot f dbar)
  -- Step 2: verify the two crossing chain edges are distinct and all other cut edges have weight 0.
  have hne_edges : s(realDepot d, facilityVertex (vs.head hR.1)) ≠
      s(facilityVertex (vs.getLast hR.1), copyDepot dbar) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact absurd ha (realDepot_ne_facilityVertex _ _)
    · exact absurd ha (realDepot_ne_copyDepot _ _)
  rw [cutEdgeVal_def,
    ← Finset.sum_filter_add_sum_filter_not (facilityCut (D := D) S) (fun e ↦ ξ e = 1)]
  have hzero : ∑ e ∈ (facilityCut (D := D) S).filter (fun e ↦ ξ e ≠ 1), ξ e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hne1 := (Finset.mem_filter.mp he).2
    rcases hR.2.2.1 e with h0 | h1
    · exact h0
    · exact absurd h1 hne1
  rw [hzero, add_zero, hcut_edges, Finset.sum_pair hne_edges,
    route_head_edge_eq_one hR, route_last_edge_eq_one hR]
  exact one_add_one_eq_two

/-- **Elementary path-constraint equivalence**: for a simple route `(d, vs, dbar)` induced by a
binary edge selector `ξ`, the return depot differs from the starting depot (`dbar ≠ d`) if and only
if the elementary path constraint for `(vs.toFinset, vs.head _, vs.getLast _,
(elemDepotPartition d).1, (elemDepotPartition d).2)` is violated. -/
theorem isInducedSimpleRoute_elemPathConstraint_violated_iff {D F : Type*}
    [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F]
    {ξ : Sym2 (SplitDepotVertex D F) → ℝ} {d : D} {vs : List F} {dbar : D}
    (hR : IsInducedSimpleRoute ξ d vs dbar) :
    dbar ≠ d ↔
      ¬ SatisfiesPathConstraint ξ vs.toFinset (vs.head hR.1) (vs.getLast hR.1)
        (elemDepotPartition d).1 (elemDepotPartition d).2 := by
  rw [satisfiesPathConstraint_iff, mem_edges_cut_of_isInducedSimpleRoute hR,
    depotStarCount_elem_fst_of_isInducedSimpleRoute hR,
    depotStarCount_elem_snd_of_isInducedSimpleRoute hR]
  by_cases hdb : dbar = d
  · simp [hdb]
  · simp [hdb]

end ElementaryPathConstraint

/-! ### 4. Concrete multi-depot witness -/

section Witness

/-- Concrete 3-depot, 3-facility split-depot witness: a two-route assignment `R₁ = (0, [0], 2)`
(open mismatch `2 ≠ 0`) and `R₂ = (1, [1, 2], 1)` (valid closed route returning to depot `1`),
verifying that `elemDepotPartition` is balanced, violates the elementary path constraint on `R₁`,
and satisfies it on `R₂`. -/
theorem exists_nontrivial_elemPathConstraint_witness :
    ∃ (ξ₁ ξ₂ : Sym2 (SplitDepotVertex (Fin 3) (Fin 3)) → ℝ),
      IsBalancedDepotPartition (elemDepotPartition (0 : Fin 3)).1
        (elemDepotPartition (0 : Fin 3)).2 ∧
      IsInducedSimpleRoute ξ₁ (0 : Fin 3) [(0 : Fin 3)] (2 : Fin 3) ∧
      ¬ SatisfiesPathConstraint ξ₁ {(0 : Fin 3)} 0 0
        (elemDepotPartition (0 : Fin 3)).1 (elemDepotPartition (0 : Fin 3)).2 ∧
      IsInducedSimpleRoute ξ₂ (1 : Fin 3) [(1 : Fin 3), (2 : Fin 3)] (1 : Fin 3) ∧
      SatisfiesPathConstraint ξ₂ {(1 : Fin 3), (2 : Fin 3)} 1 2
        (elemDepotPartition (1 : Fin 3)).1 (elemDepotPartition (1 : Fin 3)).2 := by
  classical
  let ξ₁ : Sym2 (SplitDepotVertex (Fin 3) (Fin 3)) → ℝ := fun e ↦
    if e = s(realDepot (0 : Fin 3), facilityVertex (0 : Fin 3)) ∨
       e = s(facilityVertex (0 : Fin 3), copyDepot (2 : Fin 3)) then 1 else 0
  let ξ₂ : Sym2 (SplitDepotVertex (Fin 3) (Fin 3)) → ℝ := fun e ↦
    if e = s(realDepot (1 : Fin 3), facilityVertex (1 : Fin 3)) ∨
       e = s(facilityVertex (1 : Fin 3), facilityVertex (2 : Fin 3)) ∨
       e = s(facilityVertex (2 : Fin 3), copyDepot (1 : Fin 3)) then 1 else 0
  have hR₁ : IsInducedSimpleRoute ξ₁ (0 : Fin 3) [(0 : Fin 3)] (2 : Fin 3) := by
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun e ↦ ?_, ?_⟩
    · dsimp only [ξ₁]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro e _ _
      simp only [ξ₁, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons,
        List.not_mem_nil, or_false]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun h2 ↦ absurd h2 h⟩
  have hR₂ : IsInducedSimpleRoute ξ₂ (1 : Fin 3) [(1 : Fin 3), (2 : Fin 3)] (1 : Fin 3) := by
    refine ⟨List.cons_ne_nil _ _, by decide, fun e ↦ ?_, ?_⟩
    · dsimp only [ξ₂]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro e _ _
      simp only [ξ₂, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons,
        List.not_mem_nil, or_false]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun h2 ↦ absurd h2 h⟩
  have hviol :=
    (isInducedSimpleRoute_elemPathConstraint_violated_iff hR₁).mp (by decide : (2 : Fin 3) ≠ 0)
  have hsat : SatisfiesPathConstraint ξ₂ ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) 1 2
      (elemDepotPartition (1 : Fin 3)).1 (elemDepotPartition (1 : Fin 3)).2 := by
    by_contra hnot
    have hneq := (isInducedSimpleRoute_elemPathConstraint_violated_iff hR₂).mpr
      (by simpa [List.toFinset_cons, List.toFinset_nil] using hnot)
    exact hneq rfl
  refine ⟨ξ₁, ξ₂, isBalancedDepotPartition_elemDepotPartition 0, hR₁, ?_, hR₂, hsat⟩
  simpa [List.toFinset_cons, List.toFinset_nil] using hviol

end Witness

end Optimization

end
