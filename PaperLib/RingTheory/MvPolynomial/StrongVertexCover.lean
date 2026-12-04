/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Ideal.AssociatedSymbolicPower
public import PaperLib.RingTheory.MvPolynomial.WeightedEdgeIdeal

import PaperLib.RingTheory.MvPolynomial.MonomialSymbolic

/-!
# Strong Vertex Covers and Primary Decomposition for Weighted Edge Ideals

This module develops the combinatorial and commutative-algebraic theory of strong vertex covers
for weighted digraphs (`Digraph V`, `w : V → ℕ`) and their associated primary decompositions and
associated-prime symbolic powers of weighted edge ideals `MvPolynomial.weightedEdgeIdeal R D w`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Digraph.IsVertexCover`, `PaperLib.Digraph.IsMinimalVertexCover`: vertex covers and
  inclusion-minimal vertex covers of a digraph.
* `PaperLib.Digraph.nonTrivialWeightVertices`: the nontrivial weight locus `{v : V | 2 ≤ w v}`.
* `PaperLib.Digraph.layerOne`, `PaperLib.Digraph.layerTwo`, `PaperLib.Digraph.layerThree`: the
  Pitones–Reyes–Toledo three-layer partition `C = L₁^D(C) ⊔ L₂^D(C) ⊔ L₃^D(C)`.
* `PaperLib.Digraph.IsStrongVertexCover`, `PaperLib.Digraph.HasMinimalStrongProperty`: strong
  vertex covers and the minimal-strong property for vertex-weighted digraphs.
* `PaperLib.MvPolynomial.strongCoverExponent`, `PaperLib.MvPolynomial.strongCoverIdeal`,
  `PaperLib.MvPolynomial.strongCoverIdealFinset`: primary exponent vectors and primary ideals
  attached to strong vertex covers.
* `PaperLib.MvPolynomial.strongWitnessWeights`: explicit weight profile `(1, 2, 2)` on `Fin 3`.

## Main results

* `PaperLib.Digraph.isVertexCover_iff_isVertexCover_toSimpleGraphInclusive`,
  `PaperLib.Digraph.IsOrientationOf.isVertexCover_iff`,
  `PaperLib.Digraph.IsOrientationOf.isMinimalVertexCover_iff`: comparison of digraph vertex
  covers with inclusive underlying simple graphs and orientations.
* `PaperLib.Digraph.layerThree_eq_empty_iff_isMinimalVertexCover`,
  `PaperLib.Digraph.isStrongVertexCover_iff_sdiff_layerOne`,
  `PaperLib.Digraph.IsStrongVertexCover.congr_weight`,
  `PaperLib.Digraph.IsMinimalVertexCover.isStrongVertexCover`,
  `PaperLib.Digraph.hasMinimalStrongProperty_of_forall_nonTrivialWeight_isSink`,
  `PaperLib.Digraph.isStrongVertexCover_univ_iff_biUnion_outNeighborSet_eq_univ`: structural
  layer, source-invariance, minimality, sink, and full-set criteria for strong vertex covers.
* `PaperLib.MvPolynomial.isPPrimary_strongCoverIdeal`,
  `PaperLib.MvPolynomial.weightedEdgeIdeal_eq_iInf_strongCoverIdeal`,
  `PaperLib.MvPolynomial.isMinimalPrimaryDecomposition_strongCoverIdealFinset`,
  `PaperLib.MvPolynomial.associatedPrimes_weightedEdgeIdeal_eq`,
  `PaperLib.MvPolynomial.maximalAssociatedPrimes_weightedEdgeIdeal_iff`: Pitones–Reyes–Toledo
  minimal primary decomposition and associated primes of weighted edge ideals.
* `PaperLib.MvPolynomial.associatedSymbolicPow_weightedEdgeIdeal_eq_iInf_maximal`,
  `PaperLib.MvPolynomial.associatedSymbolicPow_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ`
  (universal-cover collapse): Cooper–Embree–Hà–Hoefel component grouping and symbolic-ordinary
  power collapse.
* `PaperLib.MvPolynomial.isMinimalPrimaryDecomposition_orientedPath_three`,
  `PaperLib.MvPolynomial.not_hasMinimalStrongProperty_orientedPath_three`,
  `PaperLib.MvPolynomial.hasMinimalStrongProperty_orientedPath_three_sink`: concrete `Fin 3`
  oriented-path witnesses over `ℚ`.

## References

* Y. Pitones, E. Reyes, and J. Toledo, *Monomial ideals of weighted oriented graphs*,
  Electron. J. Combin. **26** (2019), no. 3, Paper No. 3.44, `doi:10.37236/8479`.
* P. Gimenez, J. Martínez-Bernal, A. Simis, R. H. Villarreal, and C. E. Vivares, *Symbolic powers
  of monomial ideals and Cohen–Macaulay vertex-weighted digraphs*, in *Singularities, Algebraic
  Geometry, Commutative Algebra, and Related Topics*, Springer, Cham, 2018, pp. 491–510,
  `doi:10.1007/978-3-319-96827-8_21`.
* S. M. Cooper, R. J. D. Embree, H. T. Hà, and A. H. Hoefel, *Symbolic powers of monomial ideals*,
  Proc. Edinb. Math. Soc. (2) **60** (2017), no. 1, 39–55, `doi:10.1017/s0013091516000110`.
* R. H. Villarreal, *Monomial Algebras*, Pure and Applied Mathematics **238**, Marcel Dekker,
  New York, 2001, `doi:10.1201/9780824746193`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics **260**, Springer,
  London, 2011, `doi:10.1007/978-0-85729-106-6`.

## Tags

strong vertex cover, weighted edge ideal, primary decomposition, associated primes, symbolic power
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph

/-! ### 1. Vertex covers, layer decompositions, and strong vertex covers -/

section VertexCoversAndLayers

variable {V : Type*}

/-- A subset `C : Set V` is a vertex cover of a digraph `D` if every arc of `D` has at least one
endpoint in `C`. -/
@[expose] def IsVertexCover (D : Digraph V) (C : Set V) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → u ∈ C ∨ v ∈ C

/-- Definitional unfolding of `PaperLib.Digraph.IsVertexCover`. -/
lemma isVertexCover_def (D : Digraph V) (C : Set V) :
    IsVertexCover D C = ∀ ⦃u v : V⦄, D.Adj u v → u ∈ C ∨ v ∈ C := rfl

/-- Characterization of `PaperLib.Digraph.IsVertexCover`. -/
@[grind =] theorem isVertexCover_iff {D : Digraph V} {C : Set V} :
    IsVertexCover D C ↔ ∀ ⦃u v : V⦄, D.Adj u v → u ∈ C ∨ v ∈ C := .rfl

/-- The full vertex set `Set.univ` is always a vertex cover of `D`. -/
@[simp] theorem isVertexCover_univ (D : Digraph V) : IsVertexCover D Set.univ :=
  fun _ _ _ ↦ .inl (Set.mem_univ _)

/-- On a loopless digraph `D`, vertex covers of `D` coincide with vertex covers of
`D.toSimpleGraphInclusive`. -/
theorem isVertexCover_iff_isVertexCover_toSimpleGraphInclusive {D : Digraph V}
    (hloop : D.IsLoopless) {C : Set V} :
    IsVertexCover D C ↔ D.toSimpleGraphInclusive.IsVertexCover C := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ h ?_⟩
  · rcases huv.2 with huv' | hvu'
    · exact h huv'
    · exact (h hvu').symm
  · rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hloop.ne_of_adj huv, .inl huv⟩

/-- Vertex covers of an orientation `D` of a simple graph `G` coincide with vertex covers of `G`.
-/
theorem IsOrientationOf.isVertexCover_iff {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {C : Set V} :
    IsVertexCover D C ↔ G.IsVertexCover C := by
  rw [← h.toSimpleGraphInclusive_eq]
  exact isVertexCover_iff_isVertexCover_toSimpleGraphInclusive h.isLoopless

/-- A subset `C : Set V` is a minimal vertex cover of `D` if it is inclusion-minimal among vertex
covers of `D`. -/
@[expose] def IsMinimalVertexCover (D : Digraph V) (C : Set V) : Prop :=
  Minimal (IsVertexCover D) C

/-- Definitional unfolding of `PaperLib.Digraph.IsMinimalVertexCover`. -/
lemma isMinimalVertexCover_def (D : Digraph V) (C : Set V) :
    IsMinimalVertexCover D C = Minimal (IsVertexCover D) C := rfl

/-- Every minimal vertex cover of `D` is a vertex cover of `D`. -/
theorem IsMinimalVertexCover.isVertexCover {D : Digraph V} {C : Set V}
    (hC : IsMinimalVertexCover D C) : IsVertexCover D C := hC.1

/-- Characterization of `PaperLib.Digraph.IsMinimalVertexCover`. -/
@[grind =] theorem IsMinimalVertexCover.iff {D : Digraph V} {C : Set V} :
    IsMinimalVertexCover D C ↔
      IsVertexCover D C ∧ ∀ ⦃C' : Set V⦄, IsVertexCover D C' → C' ⊆ C → C ⊆ C' := .rfl

/-- Minimal vertex covers of an orientation `D` of a simple graph `G` coincide with minimal vertex
covers of `G`. -/
theorem IsOrientationOf.isMinimalVertexCover_iff {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {C : Set V} :
    IsMinimalVertexCover D C ↔ G.IsMinimalVertexCover C := by
  have hpred : IsVertexCover D = G.IsVertexCover :=
    funext fun C' ↦ propext (IsOrientationOf.isVertexCover_iff h)
  rw [isMinimalVertexCover_def, SimpleGraph.isMinimalVertexCover_def, hpred]

/-- The set `{v : V | 2 ≤ w v}` of vertices carrying nontrivial weights under `w : V → ℕ`. -/
@[expose] def nonTrivialWeightVertices (w : V → ℕ) : Set V := {v : V | 2 ≤ w v}

/-- Definitional unfolding of `PaperLib.Digraph.nonTrivialWeightVertices`. -/
lemma nonTrivialWeightVertices_def (w : V → ℕ) :
    nonTrivialWeightVertices w = {v : V | 2 ≤ w v} := rfl

/-- Membership characterization for `PaperLib.Digraph.nonTrivialWeightVertices`. -/
@[simp, grind =] theorem mem_nonTrivialWeightVertices_iff {w : V → ℕ} {v : V} :
    v ∈ nonTrivialWeightVertices w ↔ 2 ≤ w v := .rfl

/-- For positive weights `1 ≤ w v`, nontrivial weight `2 ≤ w v` is equivalent to `w v ≠ 1`. -/
theorem mem_nonTrivialWeightVertices_iff_ne_one {w : V → ℕ} {v : V} (hw : 1 ≤ w v) :
    v ∈ nonTrivialWeightVertices w ↔ w v ≠ 1 := by
  rw [mem_nonTrivialWeightVertices_iff]; omega

/-- First layer `L₁^D(C)` of `C`: vertices in `C` with at least one out-neighbor outside `C`. -/
@[expose] def layerOne (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty}

/-- Definitional unfolding of `PaperLib.Digraph.layerOne`. -/
lemma layerOne_def (D : Digraph V) (C : Set V) :
    layerOne D C = {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty} := rfl

/-- Second layer `L₂^D(C)` of `C`: vertices in `C \ L₁^D(C)` with at least one in-neighbor outside
`C`. -/
@[expose] def layerTwo (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | x ∉ layerOne D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty}

/-- Definitional unfolding of `PaperLib.Digraph.layerTwo`. -/
lemma layerTwo_def (D : Digraph V) (C : Set V) :
    layerTwo D C = {x ∈ C | x ∉ layerOne D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty} := rfl

/-- Third layer `L₃^D(C)` of `C`: vertices in `C \ (L₁^D(C) ∪ L₂^D(C))`. -/
@[expose] def layerThree (D : Digraph V) (C : Set V) : Set V :=
  C \ (layerOne D C ∪ layerTwo D C)

/-- Definitional unfolding of `PaperLib.Digraph.layerThree`. -/
lemma layerThree_def (D : Digraph V) (C : Set V) :
    layerThree D C = C \ (layerOne D C ∪ layerTwo D C) := rfl

/-- Membership characterization for `PaperLib.Digraph.layerOne`. -/
@[grind =] theorem mem_layerOne_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ layerOne D C ↔ x ∈ C ∧ ¬ D.outNeighborSet x ⊆ C := by
  rw [layerOne_def, Set.mem_ofPred_eq, Set.not_subset]
  exact and_congr_right fun _ ↦ by simp [Set.Nonempty, Set.mem_inter_iff]

/-- Membership characterization for `PaperLib.Digraph.layerTwo`. -/
@[grind =] theorem mem_layerTwo_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ layerTwo D C ↔ x ∈ C ∧ D.outNeighborSet x ⊆ C ∧ ¬ D.inNeighborSet x ⊆ C := by
  rw [layerTwo_def, Set.mem_ofPred_eq, mem_layerOne_iff]
  refine and_congr_right fun hxC ↦ and_congr ?_ ?_
  · rw [not_and, imp_iff_right hxC, not_not]
  · simp [Set.Nonempty, Set.not_subset, Set.mem_inter_iff]

/-- Membership characterization for `PaperLib.Digraph.layerThree`. -/
@[grind =] theorem mem_layerThree_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ layerThree D C ↔ x ∈ C ∧ D.outNeighborSet x ⊆ C ∧ D.inNeighborSet x ⊆ C := by
  rw [layerThree_def, Set.mem_sdiff, Set.mem_union, mem_layerOne_iff, mem_layerTwo_iff]
  tauto

/-- Every vertex in `PaperLib.Digraph.layerOne D C` belongs to `C`. -/
theorem layerOne_subset (D : Digraph V) {C : Set V} : layerOne D C ⊆ C :=
  fun _ hx ↦ (mem_layerOne_iff.mp hx).1

/-- Every vertex in `PaperLib.Digraph.layerTwo D C` belongs to `C`. -/
theorem layerTwo_subset (D : Digraph V) {C : Set V} : layerTwo D C ⊆ C :=
  fun _ hx ↦ (mem_layerTwo_iff.mp hx).1

/-- Every vertex in `PaperLib.Digraph.layerThree D C` belongs to `C`. -/
theorem layerThree_subset (D : Digraph V) {C : Set V} : layerThree D C ⊆ C :=
  fun _ hx ↦ (mem_layerThree_iff.mp hx).1

/-- `PaperLib.Digraph.layerOne D C` and `PaperLib.Digraph.layerTwo D C` are disjoint. -/
theorem disjoint_layerOne_layerTwo (D : Digraph V) (C : Set V) :
    Disjoint (layerOne D C) (layerTwo D C) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (mem_layerOne_iff.mp hx₁).2 (mem_layerTwo_iff.mp hx₂).2.1

/-- `PaperLib.Digraph.layerTwo D C ∪ PaperLib.Digraph.layerThree D C = C \ layerOne D C`. -/
theorem layerTwo_union_layerThree_eq_sdiff (D : Digraph V) (C : Set V) :
    layerTwo D C ∪ layerThree D C = C \ layerOne D C := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, mem_layerOne_iff, mem_layerTwo_iff, mem_layerThree_iff]
  tauto

/-- Neighborhood characterization of `PaperLib.Digraph.layerThree D C`. -/
theorem mem_layerThree_iff_neighborSet_subset {D : Digraph V} {C : Set V} {x : V} :
    x ∈ layerThree D C ↔ x ∈ C ∧ D.outNeighborSet x ⊆ C ∧ D.inNeighborSet x ⊆ C :=
  mem_layerThree_iff

/-- Set characterization of `PaperLib.Digraph.layerThree D C`. -/
theorem layerThree_eq (D : Digraph V) (C : Set V) :
    layerThree D C = {x ∈ C | D.outNeighborSet x ⊆ C ∧ D.inNeighborSet x ⊆ C} := by
  ext x; exact mem_layerThree_iff

/-- The first layer of `Set.univ` is empty. -/
@[simp] theorem layerOne_univ (D : Digraph V) : layerOne D Set.univ = ∅ := by
  ext x; simp [mem_layerOne_iff]

/-- The second layer of `Set.univ` is empty. -/
@[simp] theorem layerTwo_univ (D : Digraph V) : layerTwo D Set.univ = ∅ := by
  ext x; simp [mem_layerTwo_iff]

/-- The third layer of `Set.univ` is `Set.univ`. -/
@[simp] theorem layerThree_univ (D : Digraph V) : layerThree D Set.univ = Set.univ := by
  ext x; simp [mem_layerThree_iff]

/-- If `C` is a vertex cover of `D` (even permitting self-loops) with empty third layer
`layerThree D C = ∅`, then `C` is a minimal vertex cover of `D`. -/
theorem isMinimalVertexCover_of_layerThree_eq_empty {D : Digraph V} {C : Set V}
    (hC : IsVertexCover D C) (h3 : layerThree D C = ∅) : IsMinimalVertexCover D C := by
  refine ⟨hC, fun C' hC' hsub x hxC ↦ ?_⟩
  have hx_not3 : x ∉ layerThree D C := h3 ▸ Set.notMem_empty x
  rw [mem_layerThree_iff] at hx_not3
  push Not at hx_not3
  rcases Classical.em (D.outNeighborSet x ⊆ C) with hout | hout
  · obtain ⟨y, hy_in, hyC⟩ := Set.not_subset.mp (hx_not3 hxC hout)
    exact (hC' hy_in).resolve_left fun h ↦ hyC (hsub h)
  · obtain ⟨y, hy_out, hyC⟩ := Set.not_subset.mp hout
    exact (hC' hy_out).resolve_right fun h ↦ hyC (hsub h)

/-- For any vertex cover `C` of a loopless digraph `D`, `layerThree D C = ∅` if and only if `C` is
a minimal vertex cover of `D`. -/
theorem layerThree_eq_empty_iff_isMinimalVertexCover {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set V} (hC : IsVertexCover D C) :
    layerThree D C = ∅ ↔ IsMinimalVertexCover D C := by
  refine ⟨isMinimalVertexCover_of_layerThree_eq_empty hC, fun hmin ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx3
  obtain ⟨hxC, hx_out, hx_in⟩ := mem_layerThree_iff.mp hx3
  have hcov : IsVertexCover D (C \ {x}) := by
    intro u v huv
    by_cases hux : u = x
    · subst hux; exact .inr ⟨hx_out huv, (hloop.ne_of_adj huv).symm⟩
    · by_cases hvx : v = x
      · subst hvx; exact .inl ⟨hx_in huv, hloop.ne_of_adj huv⟩
      · exact (hC huv).imp (fun huC ↦ ⟨huC, hux⟩) (fun hvC ↦ ⟨hvC, hvx⟩)
  exact (hmin.2 hcov Set.sdiff_subset hxC).2 rfl

/-- A vertex cover `C` of `D` is a strong vertex cover with respect to weights `w : V → ℕ` if
every `x ∈ layerThree D C` admits an in-neighbor `y ∈ layerTwo D C ∪ layerThree D C` with
nontrivial weight `2 ≤ w y`. -/
@[expose] def IsStrongVertexCover (D : Digraph V) (w : V → ℕ) (C : Set V) : Prop :=
  IsVertexCover D C ∧
    ∀ x ∈ layerThree D C,
      (D.inNeighborSet x ∩ nonTrivialWeightVertices w ∩ (layerTwo D C ∪ layerThree D C)).Nonempty

/-- Definitional unfolding of `PaperLib.Digraph.IsStrongVertexCover`. -/
lemma isStrongVertexCover_def (D : Digraph V) (w : V → ℕ) (C : Set V) :
    IsStrongVertexCover D w C =
      (IsVertexCover D C ∧
        ∀ x ∈ layerThree D C,
          (D.inNeighborSet x ∩ nonTrivialWeightVertices w ∩
            (layerTwo D C ∪ layerThree D C)).Nonempty) := rfl

/-- Every strong vertex cover is a vertex cover. -/
theorem IsStrongVertexCover.isVertexCover {D : Digraph V} {w : V → ℕ} {C : Set V}
    (h : IsStrongVertexCover D w C) : IsVertexCover D C := h.1

/-- Characterization of `IsStrongVertexCover D w C` using `C \ layerOne D C`. -/
theorem isStrongVertexCover_iff_sdiff_layerOne {D : Digraph V} {w : V → ℕ} {C : Set V} :
    IsStrongVertexCover D w C ↔
      IsVertexCover D C ∧
        ∀ x ∈ layerThree D C,
          (D.inNeighborSet x ∩ nonTrivialWeightVertices w ∩ (C \ layerOne D C)).Nonempty := by
  rw [isStrongVertexCover_def, layerTwo_union_layerThree_eq_sdiff]

/-- Strong vertex cover membership depends only on the weights of non-source vertices. -/
theorem IsStrongVertexCover.congr_weight {D : Digraph V} {w₁ w₂ : V → ℕ} {C : Set V}
    (h : ∀ v : V, ¬ D.IsSource v → w₁ v = w₂ v) :
    IsStrongVertexCover D w₁ C ↔ IsStrongVertexCover D w₂ C := by
  have himp : ∀ {a b : V → ℕ}, (∀ v : V, ¬ D.IsSource v → a v = b v) →
      IsStrongVertexCover D a C → IsStrongVertexCover D b C := by
    intro a b hab ha
    refine ⟨ha.1, fun x hx3 ↦ ?_⟩
    obtain ⟨y, ⟨hy_in, hy_a⟩, hy23⟩ := ha.2 x hx3
    have hy_not_src : ¬ D.IsSource y := by
      rcases hy23 with hy2 | hy3
      · obtain ⟨u, hu_in⟩ := Set.not_subset.mp (mem_layerTwo_iff.mp hy2).2.2
        exact fun hsrc ↦ hsrc u hu_in.1
      · obtain ⟨z, ⟨hz_in, _⟩, _⟩ := ha.2 y hy3
        exact fun hsrc ↦ hsrc z hz_in
    refine ⟨y, ⟨hy_in, ?_⟩, hy23⟩
    rwa [mem_nonTrivialWeightVertices_iff, ← hab y hy_not_src]
  exact ⟨himp h, himp fun v hv ↦ (h v hv).symm⟩

/-- Every minimal vertex cover of a loopless digraph `D` is a strong vertex cover for any weight
function `w`. -/
theorem IsMinimalVertexCover.isStrongVertexCover {D : Digraph V} (hloop : D.IsLoopless)
    (w : V → ℕ) {C : Set V} (hC : IsMinimalVertexCover D C) :
    IsStrongVertexCover D w C := by
  refine ⟨hC.isVertexCover, fun x hx3 ↦ ?_⟩
  have h3 := (layerThree_eq_empty_iff_isMinimalVertexCover hloop hC.isVertexCover).mpr hC
  rw [h3] at hx3
  exact False.elim hx3

/-- A weighted digraph `(D, w)` has the minimal-strong property if every strong vertex cover of
`(D, w)` is a minimal vertex cover of `D`. -/
@[expose] def HasMinimalStrongProperty (D : Digraph V) (w : V → ℕ) : Prop :=
  ∀ C : Set V, IsStrongVertexCover D w C → IsMinimalVertexCover D C

/-- Definitional unfolding of `PaperLib.Digraph.HasMinimalStrongProperty`. -/
lemma hasMinimalStrongProperty_def (D : Digraph V) (w : V → ℕ) :
    HasMinimalStrongProperty D w =
      ∀ C : Set V, IsStrongVertexCover D w C → IsMinimalVertexCover D C := rfl

/-- Characterization of `PaperLib.Digraph.HasMinimalStrongProperty`. -/
@[grind =] theorem hasMinimalStrongProperty_iff {D : Digraph V} {w : V → ℕ} :
    HasMinimalStrongProperty D w ↔
      ∀ C : Set V, IsStrongVertexCover D w C → IsMinimalVertexCover D C := .rfl

/-- If every nontrivially weighted vertex (`2 ≤ w v`) is a sink of `D`, then `(D, w)` has the
minimal-strong property (even on digraphs permitting self-loops). -/
theorem hasMinimalStrongProperty_of_forall_nonTrivialWeight_isSink {D : Digraph V} {w : V → ℕ}
    (hsink : ∀ v : V, 2 ≤ w v → D.IsSink v) : HasMinimalStrongProperty D w := by
  intro C hC
  have h3 : layerThree D C = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx3
    obtain ⟨y, ⟨hy_in, hy_w⟩, _⟩ := hC.2 x hx3
    exact hsink y hy_w x hy_in
  exact isMinimalVertexCover_of_layerThree_eq_empty hC.isVertexCover h3

/-- The full vertex set `Set.univ` is a strong vertex cover of `(D, w)` if and only if every vertex
of `D` is an out-neighbor of some nontrivially weighted vertex. -/
theorem isStrongVertexCover_univ_iff_biUnion_outNeighborSet_eq_univ (D : Digraph V) (w : V → ℕ) :
    IsStrongVertexCover D w Set.univ ↔
      (⋃ v ∈ nonTrivialWeightVertices w, D.outNeighborSet v) = Set.univ := by
  rw [isStrongVertexCover_def, Set.eq_univ_iff_forall]
  simp only [isVertexCover_univ, true_and, layerThree_univ, layerTwo_univ, Set.empty_union,
    Set.mem_univ, Set.inter_univ, forall_true_left, Set.mem_iUnion,
    mem_nonTrivialWeightVertices_iff, mem_outNeighborSet_iff, Set.Nonempty, Set.mem_inter_iff,
    mem_inNeighborSet_iff, exists_prop]
  exact ⟨fun h x ↦ let ⟨v, hvw, hvx⟩ := h x; ⟨v, hvx, hvw⟩,
    fun h x ↦ let ⟨v, hvx, hvw⟩ := h x; ⟨v, hvw, hvx⟩⟩

end VertexCoversAndLayers

end PaperLib.Digraph

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open PaperLib.Digraph

/-! ### 2. Strong-cover primary ideals and minimal primary decomposition -/

section StrongCoverIdeals

variable {V : Type*}

private lemma ideal_pow_mem_of_pos {A : Type*} [CommSemiring A] {I : Ideal A} {x : A}
    (hx : x ∈ I) {n : ℕ} (hn : 1 ≤ n) : x ^ n ∈ I := by
  rw [← Nat.sub_add_cancel hn, pow_succ]
  exact I.mul_mem_left _ hx

private lemma mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree {D : Digraph V} {C : Set V}
    {v : V} (hv : v ∈ layerTwo D C ∪ layerThree D C) : v ∈ C \ layerOne D C := by
  rwa [← layerTwo_union_layerThree_eq_sdiff]

private lemma mem_layerTwo_union_layerThree_of_mem_sdiff {D : Digraph V} {C : Set V}
    {v : V} (hv : v ∈ C \ layerOne D C) : v ∈ layerTwo D C ∪ layerThree D C := by
  rwa [layerTwo_union_layerThree_eq_sdiff]

/-- Exponent vector attached to a vertex set `C : Set V` in `(D, w)`: `1` on `layerOne D C`,
`w v` on `layerTwo D C ∪ layerThree D C`, and `0` outside `C`. -/
@[expose] noncomputable def strongCoverExponent [Finite V] (D : Digraph V) (w : V → ℕ)
    (C : Set V) : V →₀ ℕ :=
  let _ := Classical.decPred (· ∈ layerOne D C)
  let _ := Classical.decPred (· ∈ C)
  Finsupp.onFinset (Set.toFinite C).toFinset
    (fun v ↦ if v ∈ layerOne D C then 1 else if v ∈ C then w v else 0)
    (fun v hv ↦ by
      simp only [Set.Finite.mem_toFinset]
      by_contra hnot
      have h1 : v ∉ layerOne D C := fun h ↦ hnot (layerOne_subset D h)
      simp [h1, hnot] at hv)

/-- Definitional unfolding of `PaperLib.MvPolynomial.strongCoverExponent`. -/
lemma strongCoverExponent_def [Finite V] (D : Digraph V) (w : V → ℕ) (C : Set V) :
    strongCoverExponent D w C =
      let _ := Classical.decPred (· ∈ layerOne D C)
      let _ := Classical.decPred (· ∈ C)
      Finsupp.onFinset (Set.toFinite C).toFinset
        (fun v ↦ if v ∈ layerOne D C then 1 else if v ∈ C then w v else 0)
        (fun v hv ↦ by
          simp only [Set.Finite.mem_toFinset]
          by_contra hnot
          have h1 : v ∉ layerOne D C := fun h ↦ hnot (layerOne_subset D h)
          simp [h1, hnot] at hv) := rfl

/-- Evaluation of `strongCoverExponent D w C` on `layerOne D C`. -/
@[simp] theorem strongCoverExponent_apply_of_mem_layerOne [Finite V] {D : Digraph V}
    (w : V → ℕ) {C : Set V} {v : V} (hv : v ∈ layerOne D C) :
    strongCoverExponent D w C v = 1 := by
  rw [strongCoverExponent_def, Finsupp.onFinset_apply]; exact ite_eq_left hv

/-- Evaluation of `strongCoverExponent D w C` on `layerTwo D C ∪ layerThree D C`. -/
@[simp] theorem strongCoverExponent_apply_of_mem_layerTwo_union_layerThree [Finite V]
    {D : Digraph V} (w : V → ℕ) {C : Set V} {v : V}
    (hv : v ∈ layerTwo D C ∪ layerThree D C) :
    strongCoverExponent D w C v = w v := by
  have hv' := mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree hv
  rw [strongCoverExponent_def, Finsupp.onFinset_apply, ite_eq_right hv'.2, ite_eq_left hv'.1]

/-- Evaluation of `strongCoverExponent D w C` outside `C`. -/
@[simp] theorem strongCoverExponent_apply_of_notMem [Finite V] {D : Digraph V}
    (w : V → ℕ) {C : Set V} {v : V} (hv : v ∉ C) :
    strongCoverExponent D w C v = 0 := by
  have hv1 : v ∉ layerOne D C := fun h ↦ hv (layerOne_subset D h)
  rw [strongCoverExponent_def, Finsupp.onFinset_apply, ite_eq_right hv1, ite_eq_right hv]

/-- Under positive weights on `C`, the support of `strongCoverExponent D w C` equals `C`. -/
theorem coe_support_strongCoverExponent [Finite V] (D : Digraph V) {w : V → ℕ} {C : Set V}
    (hw : ∀ v ∈ C, 1 ≤ w v) : ((strongCoverExponent D w C).support : Set V) = C := by
  ext v
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  by_cases hv : v ∈ C
  · simp only [hv, iff_true]
    by_cases hv1 : v ∈ layerOne D C
    · rw [strongCoverExponent_apply_of_mem_layerOne w hv1]; exact one_ne_zero
    · have hv23 := mem_layerTwo_union_layerThree_of_mem_sdiff ⟨hv, hv1⟩
      rw [strongCoverExponent_apply_of_mem_layerTwo_union_layerThree w hv23]
      exact Nat.ne_of_gt (hw v hv)
  · simp [hv, strongCoverExponent_apply_of_notMem w hv]

/-- The strong-cover monomial ideal `I_C` associated to a vertex set `C : Set V` in `(D, w)`. -/
@[expose] noncomputable def strongCoverIdeal (R : Type*) [CommSemiring R] (D : Digraph V)
    (w : V → ℕ) (C : Set V) : Ideal (MvPolynomial V R) :=
  Ideal.span ((X '' layerOne D C) ∪
    {p : MvPolynomial V R | ∃ v ∈ layerTwo D C ∪ layerThree D C, p = X v ^ w v})

/-- Definitional unfolding of `PaperLib.MvPolynomial.strongCoverIdeal`. -/
lemma strongCoverIdeal_def (R : Type*) [CommSemiring R] (D : Digraph V) (w : V → ℕ)
    (C : Set V) :
    strongCoverIdeal R D w C =
      Ideal.span ((X '' layerOne D C) ∪
        {p : MvPolynomial V R | ∃ v ∈ layerTwo D C ∪ layerThree D C, p = X v ^ w v}) := rfl

/-- Every vertex `v ∈ layerOne D C` satisfies `X v ∈ strongCoverIdeal R D w C`. -/
theorem X_mem_strongCoverIdeal_of_mem_layerOne (R : Type*) [CommSemiring R] {D : Digraph V}
    (w : V → ℕ) {C : Set V} {v : V} (hv : v ∈ layerOne D C) :
    (X v : MvPolynomial V R) ∈ strongCoverIdeal R D w C :=
  strongCoverIdeal_def R D w C ▸ Ideal.subset_span (.inl ⟨v, hv, rfl⟩)

/-- Every vertex `v ∈ layerTwo D C ∪ layerThree D C` satisfies
`X v ^ w v ∈ strongCoverIdeal R D w C`. -/
theorem X_pow_mem_strongCoverIdeal_of_mem_layerTwo_union_layerThree (R : Type*) [CommSemiring R]
    {D : Digraph V} (w : V → ℕ) {C : Set V} {v : V}
    (hv : v ∈ layerTwo D C ∪ layerThree D C) :
    (X v : MvPolynomial V R) ^ w v ∈ strongCoverIdeal R D w C :=
  strongCoverIdeal_def R D w C ▸ Ideal.subset_span (.inr ⟨v, hv, rfl⟩)

/-- Representation of `strongCoverIdeal R D w C` as a span of monic monomials. -/
theorem strongCoverIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (D : Digraph V)
    (w : V → ℕ) (C : Set V) :
    strongCoverIdeal R D w C =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
        ((fun v : V ↦ Finsupp.single v 1) '' layerOne D C ∪
          (fun v : V ↦ Finsupp.single v (w v)) '' (layerTwo D C ∪ layerThree D C))) := by
  rw [strongCoverIdeal_def]
  congr 1; ext p
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, X_pow_eq_monomial]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨Finsupp.single v 1, .inl ⟨v, hv, rfl⟩, rfl⟩
    · exact ⟨Finsupp.single v (w v), .inr ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
    · exact .inl ⟨v, hv, rfl⟩
    · exact .inr ⟨v, hv, rfl⟩

/-- Every `strongCoverIdeal R D w C` is a monomial ideal. -/
theorem isMonomialIdeal_strongCoverIdeal (R : Type*) [CommSemiring R] (D : Digraph V)
    (w : V → ℕ) (C : Set V) : IsMonomialIdeal (strongCoverIdeal R D w C) :=
  strongCoverIdeal_eq_span_monomial R D w C ▸ isMonomialIdeal_span_monomial_image _

/-- Over `[Nontrivial R]`, characterization of monic monomial membership in
`strongCoverIdeal R D w C`. -/
theorem monomial_one_mem_strongCoverIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {D : Digraph V} {w : V → ℕ} {C : Set V} {α : V →₀ ℕ} :
    monomial α (1 : R) ∈ strongCoverIdeal R D w C ↔
      (∃ v ∈ layerOne D C, 1 ≤ α v) ∨ (∃ v ∈ layerTwo D C ∪ layerThree D C, w v ≤ α v) := by
  classical
  rw [strongCoverIdeal_eq_span_monomial, mem_ideal_span_monomial_image, support_monomial,
    ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨β, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), hle⟩
    · exact .inl ⟨v, hv, Finsupp.single_le_iff.mp hle⟩
    · exact .inr ⟨v, hv, Finsupp.single_le_iff.mp hle⟩
  · rintro (⟨v, hv, hle⟩ | ⟨v, hv, hle⟩)
    · exact ⟨Finsupp.single v 1, .inl ⟨v, hv, rfl⟩, Finsupp.single_le_iff.mpr hle⟩
    · exact ⟨Finsupp.single v (w v), .inr ⟨v, hv, rfl⟩, Finsupp.single_le_iff.mpr hle⟩

/-- Over `[Nontrivial R]`, polynomial membership criterion for `strongCoverIdeal R D w C`. -/
theorem mem_strongCoverIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {D : Digraph V} {w : V → ℕ} {C : Set V} {f : MvPolynomial V R} :
    f ∈ strongCoverIdeal R D w C ↔
      ∀ m ∈ f.support,
        (∃ v ∈ layerOne D C, 1 ≤ m v) ∨ (∃ v ∈ layerTwo D C ∪ layerThree D C, w v ≤ m v) := by
  rw [(isMonomialIdeal_strongCoverIdeal R D w C).mem_iff]
  exact forall₂_congr fun _ _ ↦ monomial_one_mem_strongCoverIdeal_iff

/-- Over `[Finite V]` and positive weights on `C`, `strongCoverIdeal R D w C` coincides with
`purePowerIdeal R (strongCoverExponent D w C)`. -/
theorem strongCoverIdeal_eq_purePowerIdeal (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} {C : Set V} (hw : ∀ v ∈ C, 1 ≤ w v) :
    strongCoverIdeal R D w C = purePowerIdeal R (strongCoverExponent D w C) := by
  rw [strongCoverIdeal_def, purePowerIdeal_def, coe_support_strongCoverExponent D hw]
  congr 1; ext p
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · refine ⟨v, layerOne_subset D hv, ?_⟩
      rw [strongCoverExponent_apply_of_mem_layerOne w hv, pow_one]
    · refine ⟨v, (mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree hv).1, ?_⟩
      rw [strongCoverExponent_apply_of_mem_layerTwo_union_layerThree w hv]
  · rintro ⟨v, hvC, rfl⟩
    by_cases hv1 : v ∈ layerOne D C
    · exact .inl ⟨v, hv1, by rw [strongCoverExponent_apply_of_mem_layerOne w hv1, pow_one]⟩
    · have hv23 := mem_layerTwo_union_layerThree_of_mem_sdiff ⟨hvC, hv1⟩
      exact .inr ⟨v, hv23,
        by rw [strongCoverExponent_apply_of_mem_layerTwo_union_layerThree w hv23]⟩

/-- Over `[CommRing R] [IsReduced R]`, under positive weights on `C`, the radical of
`strongCoverIdeal R D w C` equals `coordVarIdeal R C`. -/
theorem radical_strongCoverIdeal (R : Type*) [CommRing R] [IsReduced R]
    {D : Digraph V} {w : V → ℕ} {C : Set V} (hw : ∀ v ∈ C, 1 ≤ w v) :
    (strongCoverIdeal R D w C).radical = coordVarIdeal R C := by
  refine le_antisymm ?_ ?_
  · rw [← (isSquarefreeMonomialIdeal_coordVarIdeal R C).isRadical.radical]
    refine Ideal.radical_mono ?_
    rw [strongCoverIdeal_def, Ideal.span_le]
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨v, layerOne_subset D hv, rfl⟩
    · have hvC := (mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree hv).1
      have hX : (X v : MvPolynomial V R) ∈ coordVarIdeal R C :=
        coordVarIdeal_def R C ▸ Ideal.subset_span ⟨v, hvC, rfl⟩
      exact ideal_pow_mem_of_pos hX (hw v hvC)
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvC, rfl⟩
    by_cases hv1 : v ∈ layerOne D C
    · exact Ideal.le_radical (X_mem_strongCoverIdeal_of_mem_layerOne R w hv1)
    · refine Ideal.mem_radical_iff.mpr ⟨w v, ?_⟩
      exact X_pow_mem_strongCoverIdeal_of_mem_layerTwo_union_layerThree R w
        (mem_layerTwo_union_layerThree_of_mem_sdiff ⟨hvC, hv1⟩)

/-- Over `[CommRing R] [IsDomain R] [Finite V]`, under positive weights on `C`,
`strongCoverIdeal R D w C` is `coordVarIdeal R C`-primary. -/
theorem isPPrimary_strongCoverIdeal (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} {w : V → ℕ} {C : Set V} (hw : ∀ v ∈ C, 1 ≤ w v) :
    (strongCoverIdeal R D w C).IsPPrimary (coordVarIdeal R C) := by
  have hsupp := coe_support_strongCoverExponent D hw
  rw [strongCoverIdeal_eq_purePowerIdeal R hw]
  conv_rhs => rw [← hsupp]
  exact isPPrimary_purePowerIdeal R _

/-- The finite set of strong-cover ideals
`{strongCoverIdeal R D w C | IsStrongVertexCover D w C}` when `[Finite V]`. -/
@[expose] noncomputable def strongCoverIdealFinset (R : Type*) [CommSemiring R] [Finite V]
    (D : Digraph V) (w : V → ℕ) : Finset (Ideal (MvPolynomial V R)) :=
  let _ := Classical.decPred (fun C : Finset V ↦ IsStrongVertexCover D w (C : Set V))
  let _ := Classical.decEq (Ideal (MvPolynomial V R))
  ((Set.toFinite (Set.univ : Set V)).toFinset.powerset.filter
    (fun C : Finset V ↦ IsStrongVertexCover D w (C : Set V))).image
      (fun C : Finset V ↦ strongCoverIdeal R D w (C : Set V))

/-- Definitional unfolding of `PaperLib.MvPolynomial.strongCoverIdealFinset`. -/
lemma strongCoverIdealFinset_def (R : Type*) [CommSemiring R] [Finite V]
    (D : Digraph V) (w : V → ℕ) :
    strongCoverIdealFinset R D w =
      let _ := Classical.decPred (fun C : Finset V ↦ IsStrongVertexCover D w (C : Set V))
      let _ := Classical.decEq (Ideal (MvPolynomial V R))
      ((Set.toFinite (Set.univ : Set V)).toFinset.powerset.filter
        (fun C : Finset V ↦ IsStrongVertexCover D w (C : Set V))).image
          (fun C : Finset V ↦ strongCoverIdeal R D w (C : Set V)) := rfl

/-- Membership characterization for `PaperLib.MvPolynomial.strongCoverIdealFinset`. -/
@[grind =] theorem mem_strongCoverIdealFinset_iff {R : Type*} [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} {Q : Ideal (MvPolynomial V R)} :
    Q ∈ strongCoverIdealFinset R D w ↔
      ∃ C : Set V, IsStrongVertexCover D w C ∧ strongCoverIdeal R D w C = Q := by
  classical
  rw [strongCoverIdealFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨(C : Set V), (Finset.mem_filter.mp hC).2, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨(Set.toFinite C).toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro x _; simp
    · simpa [Set.Finite.coe_toFinset] using hC
    · simp [Set.Finite.coe_toFinset]

/-- Every strong vertex cover `C` places `strongCoverIdeal R D w C` into
`strongCoverIdealFinset R D w`. -/
theorem strongCoverIdeal_mem_strongCoverIdealFinset {R : Type*} [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} {C : Set V} (hC : IsStrongVertexCover D w C) :
    strongCoverIdeal R D w C ∈ strongCoverIdealFinset R D w :=
  mem_strongCoverIdealFinset_iff.mpr ⟨C, hC, rfl⟩

private lemma coordVarIdeal_le_coordVarIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {S T : Set V} : coordVarIdeal R S ≤ coordVarIdeal R T ↔ S ⊆ T := by
  refine ⟨fun hle v hvS ↦ ?_, fun hST ↦ coordVarIdeal_mono R hST⟩
  have hXv : (X v : MvPolynomial V R) ∈ coordVarIdeal R T :=
    hle (coordVarIdeal_def R S ▸ Ideal.subset_span ⟨v, hvS, rfl⟩)
  rw [mem_coordVarIdeal_iff, support_X] at hXv
  obtain ⟨i, hiT, hiv⟩ := hXv (Finsupp.single v 1) (Finset.mem_singleton_self _)
  by_contra hvT
  exact hiv (Finsupp.single_eq_of_ne fun heq ↦ hvT (heq ▸ hiT))

end StrongCoverIdeals

/-! ### 3. Pitones–Reyes–Toledo primary decomposition and Cooper–Embree–Hà–Hoefel symbolic theorems
-/

section PrimaryDecompositionAndSymbolic

variable {V R : Type*}

private lemma weightedEdgeMonomial_mem_strongCoverIdeal {R : Type*} [CommSemiring R]
    {D : Digraph V} {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v) {C : Set V} (hC : IsVertexCover D C)
    {u v : V} (huv : D.Adj u v) :
    weightedEdgeMonomial R w u v ∈ strongCoverIdeal R D w C := by
  rw [weightedEdgeMonomial_def]
  have hmem_v : v ∈ C → X u * X v ^ w v ∈ strongCoverIdeal R D w C := fun hvC ↦ by
    by_cases hv1 : v ∈ layerOne D C
    · exact (strongCoverIdeal R D w C).mul_mem_left (X u)
        (ideal_pow_mem_of_pos (X_mem_strongCoverIdeal_of_mem_layerOne R w hv1) (hw v))
    · have hv23 := mem_layerTwo_union_layerThree_of_mem_sdiff ⟨hvC, hv1⟩
      exact (strongCoverIdeal R D w C).mul_mem_left (X u)
        (X_pow_mem_strongCoverIdeal_of_mem_layerTwo_union_layerThree R w hv23)
  rcases hC huv with huC | hvC
  · by_cases hvC : v ∈ C
    · exact hmem_v hvC
    · have hu1 : u ∈ layerOne D C := by
        rw [mem_layerOne_iff, Set.not_subset]
        exact ⟨huC, ⟨v, huv, hvC⟩⟩
      exact (strongCoverIdeal R D w C).mul_mem_right (X v ^ w v)
        (X_mem_strongCoverIdeal_of_mem_layerOne R w hu1)
  · exact hmem_v hvC

/-- **Pitones–Reyes–Toledo intersection theorem**: for a loopless finite digraph `D` with positive
weights `1 ≤ w v`, `weightedEdgeIdeal R D w` equals the intersection of `strongCoverIdeal R D w C`
over all strong vertex covers `C` of `(D, w)`. -/
theorem weightedEdgeIdeal_eq_iInf_strongCoverIdeal [CommSemiring R] [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v) :
    weightedEdgeIdeal R D w =
      ⨅ (C : Set V) (_ : IsStrongVertexCover D w C), strongCoverIdeal R D w C := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  refine le_antisymm ?_ ?_
  · -- Step 1: Forward inclusion `I(D, w) ≤ ⨅ C strong, I_C(D, w)`.
    refine le_iInf fun C ↦ le_iInf fun hC ↦ ?_
    rw [weightedEdgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    exact weightedEdgeMonomial_mem_strongCoverIdeal hw hC.isVertexCover huv
  · -- Step 2: Reverse inclusion via a maximal `A`-avoiding independent set `T` extending `B`.
    have hmon_rhs :
        IsMonomialIdeal
          (⨅ (C : Set V) (_ : IsStrongVertexCover D w C), strongCoverIdeal R D w C) :=
      isMonomialIdeal_iInf fun C ↦ isMonomialIdeal_iInf fun _ ↦
        isMonomialIdeal_strongCoverIdeal R D w C
    refine hmon_rhs.monomialUpperSet_subset_iff.mp fun α hα ↦ ?_
    rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at hα ⊢
    by_contra hnot_mem
    let A : Set V := {v : V | 1 ≤ α v ∧ α v < w v}
    let B : Set V := {v : V | w v ≤ α v}
    let P : Finset V → Prop := fun T ↦
      (B ⊆ (T : Set V)) ∧ (∀ u ∈ T, ∀ v ∈ T, ¬ D.Adj u v) ∧
        (∀ a ∈ A, ∀ t ∈ T, ¬ D.Adj a t)
    let allV : Finset V := (Set.toFinite (Set.univ : Set V)).toFinset
    let Bfin : Finset V := (Set.toFinite B).toFinset
    have hPB : P Bfin := by
      have hmem_edge : ∀ {u v : V}, D.Adj u v → 1 ≤ α u → w v ≤ α v → False := by
        intro u v huv hau hbv
        have hne : u ≠ v := hloop.ne_of_adj huv
        have hle : weightedEdgeExponent w u v ≤ α := fun x ↦ by
          by_cases hxu : x = u
          · subst hxu; rw [weightedEdgeExponent_apply_left hne]; exact hau
          · by_cases hxv : x = v
            · subst hxv; rw [weightedEdgeExponent_apply_right hne]; exact hbv
            · rw [weightedEdgeExponent_apply_of_ne w hxu hxv]; exact Nat.zero_le _
        exact hnot_mem (monomial_one_mem_of_le hle
          (weightedEdgeMonomial_eq_monomial R w u v ▸
            weightedEdgeMonomial_mem_weightedEdgeIdeal R w huv))
      refine ⟨fun v hv ↦ by simpa [Bfin] using hv, fun u hu v hv huv ↦ ?_,
        fun a ha t ht hat ↦ ?_⟩
      · have huB : w u ≤ α u := by simpa [B, Bfin] using hu
        have hvB : w v ≤ α v := by simpa [B, Bfin] using hv
        exact hmem_edge huv ((hw u).trans huB) hvB
      · have htB : w t ≤ α t := by simpa [B, Bfin] using ht
        exact hmem_edge hat ha.1 htB
    obtain ⟨T, hT_mem, hT_max⟩ := (allV.powerset.filter P).exists_max_image Finset.card
      ⟨Bfin, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ _ ↦ by simp [allV], hPB⟩⟩
    have hPT : P T := (Finset.mem_filter.mp hT_mem).2
    -- Step 3: Verify `C = Tᶜ` is a strong vertex cover avoiding `monomial α 1`.
    let C : Set V := (T : Set V)ᶜ
    have hC_strong : IsStrongVertexCover D w C := by
      refine ⟨fun u v huv ↦ ?_, fun x hx3 ↦ ?_⟩
      · by_contra hboth
        rw [not_or] at hboth
        exact hPT.2.1 u (by simpa [C] using hboth.1) v (by simpa [C] using hboth.2) huv
      · obtain ⟨hxC, hx_out, hx_in⟩ := mem_layerThree_iff.mp hx3
        have hxT : x ∉ T := by simpa [C] using hxC
        let T' : Finset V := insert x T
        have hT'_notP : ¬ P T' := fun hPT' ↦ by
          have hle := hT_max T'
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ _ ↦ by simp [allV], hPT'⟩)
          rw [Finset.card_insert_of_notMem hxT] at hle
          omega
        have hind_T' : ∀ u ∈ T', ∀ v ∈ T', ¬ D.Adj u v := by
          intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huT
          · rcases Finset.mem_insert.mp hv with hvv | hvT
            · exact hloop u (hvv ▸ huv)
            · exact (hx_out huv) hvT
          · rcases Finset.mem_insert.mp hv with rfl | hvT
            · exact (hx_in huv) huT
            · exact hPT.2.1 u huT v hvT huv
        have hbad : ¬ ∀ a ∈ A, ∀ t ∈ T', ¬ D.Adj a t := fun hgood ↦
          hT'_notP ⟨hPT.1.trans (Finset.coe_subset.mpr (Finset.subset_insert x T)),
            hind_T', hgood⟩
        push Not at hbad
        obtain ⟨y, hyA, t, htT', hyt⟩ := hbad
        have htx : t = x := (Finset.mem_insert.mp htT').resolve_right
          fun htT ↦ hPT.2.2 y hyA t htT hyt
        subst htx
        have hy_w : y ∈ nonTrivialWeightVertices w :=
          mem_nonTrivialWeightVertices_iff.mpr (Nat.lt_of_le_of_lt hyA.1 hyA.2)
        have hy_not1 : y ∉ layerOne D C := fun hy1 ↦ by
          obtain ⟨z, hzy, hzC⟩ := Set.not_subset.mp (mem_layerOne_iff.mp hy1).2
          exact hPT.2.2 y hyA z (by simpa [C] using hzC) hzy
        exact ⟨y, ⟨hyt, hy_w⟩, mem_layerTwo_union_layerThree_of_mem_sdiff ⟨hx_in hyt, hy_not1⟩⟩
    have hα_C := (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hα) C)) hC_strong
    rw [monomial_one_mem_strongCoverIdeal_iff] at hα_C
    rcases hα_C with ⟨v, hv1, hv_pos⟩ | ⟨v, hv23, hv_w⟩
    · obtain ⟨hvC, hv_out⟩ := mem_layerOne_iff.mp hv1
      obtain ⟨t, hvt, htC⟩ := Set.not_subset.mp hv_out
      have hv_lt : α v < w v := by
        by_contra! hle
        exact (by simpa [C] using hvC : v ∉ T) (hPT.1 hle)
      exact hPT.2.2 v ⟨hv_pos, hv_lt⟩ t (by simpa [C] using htC) hvt
    · exact (mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree hv23).1 (hPT.1 hv_w)

/-- **Pitones–Reyes–Toledo minimal primary decomposition theorem**: over `[CommRing R] [IsDomain R]`
and `[Finite V]`, for any loopless digraph `D` with positive weights `1 ≤ w v`,
`strongCoverIdealFinset R D w` is a minimal primary decomposition of `weightedEdgeIdeal R D w`. -/
theorem isMinimalPrimaryDecomposition_strongCoverIdealFinset [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v) :
    (weightedEdgeIdeal R D w).IsMinimalPrimaryDecomposition (strongCoverIdealFinset R D w) := by
  classical
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · -- Step 1: Intersection of `strongCoverIdealFinset R D w` equals `weightedEdgeIdeal R D w`.
    rw [Finset.inf_eq_iInf, weightedEdgeIdeal_eq_iInf_strongCoverIdeal hloop hw]
    refine le_antisymm (le_iInf fun C ↦ le_iInf fun hC ↦
      iInf_le_of_le (strongCoverIdeal R D w C)
        (iInf_le _ (strongCoverIdeal_mem_strongCoverIdealFinset hC)))
      (le_iInf fun Q ↦ le_iInf fun hQ ↦ by
        obtain ⟨C, hC, rfl⟩ := mem_strongCoverIdealFinset_iff.mp hQ
        exact iInf_le_of_le C (iInf_le _ hC))
  · -- Step 2: Every member of `strongCoverIdealFinset R D w` is primary.
    intro Q hQ
    obtain ⟨C, _, rfl⟩ := mem_strongCoverIdealFinset_iff.mp hQ
    exact (isPPrimary_strongCoverIdeal R (fun v _ ↦ hw v)).isPrimary
  · -- Step 3: Distinct members have distinct radicals `coordVarIdeal R C`.
    intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
    obtain ⟨C₁, _, rfl⟩ := mem_strongCoverIdealFinset_iff.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨C₂, _, rfl⟩ := mem_strongCoverIdealFinset_iff.mp (Finset.mem_coe.mp hQ₂)
    rw [radical_strongCoverIdeal R (fun v _ ↦ hw v),
      radical_strongCoverIdeal R (fun v _ ↦ hw v)] at hrad
    have hC_eq : C₁ = C₂ :=
      Set.Subset.antisymm (coordVarIdeal_le_coordVarIdeal_iff.mp hrad.le)
        (coordVarIdeal_le_coordVarIdeal_iff.mp hrad.ge)
    exact hne (hC_eq ▸ rfl)
  · -- Step 4: Irredundancy via separating exponent vector `β`.
    intro Q hQ hle
    obtain ⟨C, hC, rfl⟩ := mem_strongCoverIdealFinset_iff.mp hQ
    let allV : Finset V := (Set.toFinite (Set.univ : Set V)).toFinset
    let β : V →₀ ℕ :=
      Finsupp.onFinset allV
        (fun v ↦ if v ∈ layerOne D C then 0 else if v ∈ C then w v - 1 else w v + 1)
        (fun a _ ↦ by simp [allV])
    have hβ_eval (v : V) :
        β v = if v ∈ layerOne D C then 0 else if v ∈ C then w v - 1 else w v + 1 :=
      Finsupp.onFinset_apply
    have hβ_notMem : monomial β (1 : R) ∉ strongCoverIdeal R D w C := by
      rw [monomial_one_mem_strongCoverIdeal_iff]
      rintro (⟨v, hv1, hle1⟩ | ⟨v, hv23, hlew⟩)
      · rw [hβ_eval v, ite_eq_left hv1] at hle1; omega
      · have hv' := mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree hv23
        rw [hβ_eval v, ite_eq_right hv'.2, ite_eq_left hv'.1] at hlew
        have hwv := hw v; omega
    have hβ_inf : monomial β (1 : R) ∈
        ((strongCoverIdealFinset R D w).erase (strongCoverIdeal R D w C)).inf id := by
      rw [Submodule.mem_finsetInf]
      intro Q' hQ'
      obtain ⟨hne, hQ'_mem⟩ := Finset.mem_erase.mp hQ'
      obtain ⟨C', hC', rfl⟩ := mem_strongCoverIdealFinset_iff.mp hQ'_mem
      have hC_ne : C' ≠ C := fun heq ↦ hne (heq ▸ rfl)
      rw [id_eq, monomial_one_mem_strongCoverIdeal_iff]
      by_cases hsub : C' ⊆ C
      · have hdiff : (C \ C').Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hC_ne (Set.Subset.antisymm hsub hemp)
        obtain ⟨z, hzC, hzC'⟩ := hdiff
        have hz3 : z ∈ layerThree D C := by
          rw [mem_layerThree_iff]
          exact ⟨hzC, fun u hzu ↦ hsub ((hC'.isVertexCover hzu).resolve_left hzC'),
            fun u huz ↦ hsub ((hC'.isVertexCover huz).resolve_right hzC')⟩
        obtain ⟨y, ⟨hyz, hy_w⟩, hy23⟩ := hC.2 z hz3
        have hyC' : y ∈ C' := (hC'.isVertexCover hyz).resolve_right hzC'
        have hy1' : y ∈ layerOne D C' := by
          rw [mem_layerOne_iff, Set.not_subset]
          exact ⟨hyC', ⟨z, hyz, hzC'⟩⟩
        have hy' := mem_sdiff_layerOne_of_mem_layerTwo_union_layerThree hy23
        refine .inl ⟨y, hy1', ?_⟩
        rw [hβ_eval y, ite_eq_right hy'.2, ite_eq_left hy'.1]
        rw [mem_nonTrivialWeightVertices_iff] at hy_w
        omega
      · obtain ⟨v, hvC', hvC⟩ := Set.not_subset.mp hsub
        have hv1 : v ∉ layerOne D C := fun h ↦ hvC (layerOne_subset D h)
        have hβv : β v = w v + 1 := by
          rw [hβ_eval v, ite_eq_right hv1, ite_eq_right hvC]
        by_cases hv1' : v ∈ layerOne D C'
        · exact .inl ⟨v, hv1', by omega⟩
        · exact .inr ⟨v, mem_layerTwo_union_layerThree_of_mem_sdiff ⟨hvC', hv1'⟩, by omega⟩
    exact hβ_notMem (hle hβ_inf)

/-- Characterization of the associated primes of `weightedEdgeIdeal R D w` via strong vertex
covers. -/
theorem associatedPrimes_weightedEdgeIdeal_eq [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    {P : Ideal (MvPolynomial V R)} :
    P ∈ (weightedEdgeIdeal R D w).associatedPrimes ↔
      ∃ C : Set V, IsStrongVertexCover D w C ∧ P = coordVarIdeal R C := by
  rw [← Ideal.image_radical_eq_associatedPrimes_ideal
    (isMinimalPrimaryDecomposition_strongCoverIdealFinset hloop hw)]
  simp only [Set.mem_image, Finset.mem_coe, mem_strongCoverIdealFinset_iff]
  constructor
  · rintro ⟨Q, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, radical_strongCoverIdeal R fun v _ ↦ hw v⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨strongCoverIdeal R D w C, ⟨C, hC, rfl⟩, radical_strongCoverIdeal R fun v _ ↦ hw v⟩

/-- Characterization of the maximal associated primes of `weightedEdgeIdeal R D w` via
inclusion-maximal strong vertex covers. -/
theorem maximalAssociatedPrimes_weightedEdgeIdeal_iff [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    {P : Ideal (MvPolynomial V R)} :
    P ∈ (weightedEdgeIdeal R D w).maximalAssociatedPrimes ↔
      ∃ C : Set V, Maximal (IsStrongVertexCover D w) C ∧ P = coordVarIdeal R C := by
  rw [Ideal.mem_maximalAssociatedPrimes_iff]
  constructor
  · rintro ⟨hP_ass, hP_max⟩
    obtain ⟨C, hC, rfl⟩ := (associatedPrimes_weightedEdgeIdeal_eq hloop hw).mp hP_ass
    refine ⟨C, ⟨hC, fun C' hC' hCC' ↦ ?_⟩, rfl⟩
    have hP'_ass : coordVarIdeal R C' ∈ (weightedEdgeIdeal R D w).associatedPrimes :=
      (associatedPrimes_weightedEdgeIdeal_eq hloop hw).mpr ⟨C', hC', rfl⟩
    exact coordVarIdeal_le_coordVarIdeal_iff.mp (hP_max hP'_ass (coordVarIdeal_mono R hCC'))
  · rintro ⟨C, hC_max, rfl⟩
    refine ⟨(associatedPrimes_weightedEdgeIdeal_eq hloop hw).mpr ⟨C, hC_max.1, rfl⟩,
      fun Q hQ hle ↦ ?_⟩
    obtain ⟨C', hC', rfl⟩ := (associatedPrimes_weightedEdgeIdeal_eq hloop hw).mp hQ
    exact coordVarIdeal_mono R (hC_max.2 hC' (coordVarIdeal_le_coordVarIdeal_iff.mp hle))

/-- Cooper–Embree–Hà–Hoefel component-grouping formula specialized to weighted edge ideals and
strong vertex covers. -/
theorem associatedSymbolicPow_weightedEdgeIdeal_eq_iInf_maximal [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    (s : ℕ) :
    (weightedEdgeIdeal R D w).associatedSymbolicPow s =
      ⨅ (M : Set V) (_ : Maximal (IsStrongVertexCover D w) M),
        (⨅ (C : Set V) (_ : IsStrongVertexCover D w C ∧ C ⊆ M), strongCoverIdeal R D w C) ^ s := by
  let I := weightedEdgeIdeal R D w
  have hcooper :=
    IsMonomialIdeal.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition
      (isMonomialIdeal_weightedEdgeIdeal R D w)
      (isMinimalPrimaryDecomposition_strongCoverIdealFinset hloop hw) s
  change I.associatedSymbolicPow s = _
  rw [hcooper]
  -- Step 1: Identify grouped primary components with strong vertex covers `C ⊆ M`.
  have hgroup : ∀ M : Set V,
      (⨅ (Q : Ideal (MvPolynomial V R))
        (_ : Q ∈ strongCoverIdealFinset R D w ∧ Q.radical ≤ coordVarIdeal R M), Q) =
        ⨅ (C : Set V) (_ : IsStrongVertexCover D w C ∧ C ⊆ M), strongCoverIdeal R D w C := by
    intro M
    refine le_antisymm (le_iInf fun C ↦ le_iInf fun ⟨hC, hCM⟩ ↦
      iInf_le_of_le (strongCoverIdeal R D w C)
        (iInf_le _ ⟨strongCoverIdeal_mem_strongCoverIdealFinset hC,
          (radical_strongCoverIdeal R fun v _ ↦ hw v).symm ▸ coordVarIdeal_mono R hCM⟩))
      (le_iInf fun Q ↦ le_iInf fun ⟨hQ, hQM⟩ ↦ by
        obtain ⟨C, hC, rfl⟩ := mem_strongCoverIdealFinset_iff.mp hQ
        rw [radical_strongCoverIdeal R fun v _ ↦ hw v, coordVarIdeal_le_coordVarIdeal_iff] at hQM
        exact iInf_le_of_le C (iInf_le _ ⟨hC, hQM⟩))
  -- Step 2: Reindex the infimum over maximal associated primes via `M ↦ coordVarIdeal R M`.
  refine le_antisymm ?_ ?_
  · refine le_iInf fun M ↦ le_iInf fun hM ↦ ?_
    have hm : coordVarIdeal R M ∈ I.maximalAssociatedPrimes :=
      (maximalAssociatedPrimes_weightedEdgeIdeal_iff hloop hw).mpr ⟨M, hM, rfl⟩
    have hle := iInf_le (fun m : I.maximalAssociatedPrimes ↦
      (⨅ (Q : Ideal (MvPolynomial V R))
        (_ : Q ∈ strongCoverIdealFinset R D w ∧ Q.radical ≤ m.1), Q) ^ s) ⟨coordVarIdeal R M, hm⟩
    rwa [hgroup M] at hle
  · refine le_iInf fun m ↦ ?_
    obtain ⟨M, hM, hm_eq⟩ := (maximalAssociatedPrimes_weightedEdgeIdeal_iff hloop hw).mp m.2
    have hle :
        ⨅ (M₀ : Set V) (_ : Maximal (IsStrongVertexCover D w) M₀),
          (⨅ (C : Set V) (_ : IsStrongVertexCover D w C ∧ C ⊆ M₀),
            strongCoverIdeal R D w C) ^ s ≤
          (⨅ (C : Set V) (_ : IsStrongVertexCover D w C ∧ C ⊆ M),
            strongCoverIdeal R D w C) ^ s :=
      le_trans (iInf_le _ M) (iInf_le _ hM)
    rwa [← hgroup M, ← hm_eq] at hle

/-- If `Set.univ` is a strong vertex cover of `(D, w)`, then every associated-prime symbolic power
of `weightedEdgeIdeal R D w` coincides with the corresponding ordinary power. -/
theorem associatedSymbolicPow_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ
    [CommRing R] [IsDomain R] [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ}
    (hw : ∀ v : V, 1 ≤ w v) (hU : IsStrongVertexCover D w Set.univ) (s : ℕ) :
    (weightedEdgeIdeal R D w).associatedSymbolicPow s = weightedEdgeIdeal R D w ^ s := by
  have hass : idealOfVars V R ∈ (weightedEdgeIdeal R D w).associatedPrimes := by
    rw [← coordVarIdeal_univ]
    exact (associatedPrimes_weightedEdgeIdeal_eq hloop hw).mpr ⟨Set.univ, hU, rfl⟩
  have hcol := (isMonomialIdeal_weightedEdgeIdeal R D w)
  exact hcol.associatedSymbolicPow_eq_pow_of_idealOfVars_mem_associatedPrimes hass s

end PrimaryDecompositionAndSymbolic

/-! ### 4. Domain-authentic `Fin 3` witnesses on `Digraph.orientedPath 3` -/

section Witnesses

/-- Weight profile `(1, 2, 2)` on `Fin 3`. -/
@[expose] def strongWitnessWeights : Fin 3 → ℕ := ![1, 2, 2]

/-- Weight at vertex `0` under `strongWitnessWeights`. -/
@[simp] theorem strongWitnessWeights_zero : strongWitnessWeights 0 = 1 := rfl

/-- Weight at vertex `1` under `strongWitnessWeights`. -/
@[simp] theorem strongWitnessWeights_one : strongWitnessWeights 1 = 2 := rfl

/-- Weight at vertex `2` under `strongWitnessWeights`. -/
@[simp] theorem strongWitnessWeights_two : strongWitnessWeights 2 = 2 := rfl

private lemma one_le_strongWitnessWeights (v : Fin 3) : 1 ≤ strongWitnessWeights v := by
  fin_cases v <;> decide

private lemma strongWitness_isStrong_one_two :
    IsStrongVertexCover (Digraph.orientedPath 3) strongWitnessWeights ({1, 2} : Set (Fin 3)) := by
  refine ⟨fun u v huv ↦ ?_, fun x hx3 ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all
  · have hx2 : x = 2 := by
      rcases (mem_layerThree_iff.mp hx3).1 with rfl | hx_mem
      · exfalso
        have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
          (mem_layerThree_iff.mp hx3).2.2 (show (0 : Fin 3) ∈ _ from rfl)
        simp at h0
      · exact hx_mem
    subst hx2
    refine ⟨1, ⟨rfl, mem_nonTrivialWeightVertices_iff.mpr (by decide)⟩, .inl ?_⟩
    rw [mem_layerTwo_iff]
    refine ⟨by simp, fun y hy ↦ by fin_cases y <;> simp_all, ?_⟩
    rw [Set.not_subset]; exact ⟨0, rfl, by simp⟩

/-- On `Digraph.orientedPath 3` with weights `![1, 2, 2]`, `strongCoverIdealFinset` yields a
minimal primary decomposition of `weightedEdgeIdeal ℚ (Digraph.orientedPath 3) ![1, 2, 2]`, and
the non-minimal cover `{1, 2}` is strong. -/
theorem isMinimalPrimaryDecomposition_orientedPath_three :
    (weightedEdgeIdeal ℚ (Digraph.orientedPath 3)
        strongWitnessWeights).IsMinimalPrimaryDecomposition
        (strongCoverIdealFinset ℚ (Digraph.orientedPath 3) strongWitnessWeights) ∧
      IsStrongVertexCover (Digraph.orientedPath 3) strongWitnessWeights ({1, 2} : Set (Fin 3)) :=
  ⟨isMinimalPrimaryDecomposition_strongCoverIdealFinset
      (Digraph.isOriented_orientedPath 3).isLoopless one_le_strongWitnessWeights,
    strongWitness_isStrong_one_two⟩

/-- `(Digraph.orientedPath 3, ![1, 2, 2])` does not have the minimal-strong property because
`{1, 2}` strictly contains `{1}`. -/
theorem not_hasMinimalStrongProperty_orientedPath_three :
    ¬ HasMinimalStrongProperty (Digraph.orientedPath 3) strongWitnessWeights := by
  intro hmin
  have h12_min := hmin _ strongWitness_isStrong_one_two
  have h1_cov : IsVertexCover (Digraph.orientedPath 3) ({1} : Set (Fin 3)) := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all
  have h2_mem : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
    h12_min.2 h1_cov (by intro x hx; simp_all) (by simp)
  simp at h2_mem

/-- On `Digraph.orientedPath 3`, placing nontrivial weight `2` solely on the sink `2` (`![1, 1, 2]`)
ensures the minimal-strong property. -/
theorem hasMinimalStrongProperty_orientedPath_three_sink :
    HasMinimalStrongProperty (Digraph.orientedPath 3) (![1, 1, 2] : Fin 3 → ℕ) := by
  refine hasMinimalStrongProperty_of_forall_nonTrivialWeight_isSink fun v hv ↦ ?_
  fin_cases v <;> simp at hv
  exact (Digraph.isSink_orientedPath_iff 3 2).mpr rfl

end Witnesses

end PaperLib.MvPolynomial
