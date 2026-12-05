module

public import PaperLib.Algebra.Lie.GraphLie.Basic
public import PaperLib.Combinatorics.Digraph.ArcReversal
public import Mathlib.Algebra.Lie.Free

import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import TauCeti.Algebra.Lie.Quotient

/-!
# Orientation-Reversal Isomorphisms of Graph Lie Algebras and Free Two-Step Nilpotent Lie Algebras

This module develops edge-reversal and relabeling operators on directed graphs, establishes
characteristic-free Lie algebra isomorphisms of `PaperLib.LieAlgebra.GraphLie R D c` under local,
label-simultaneous, and arbitrary uniquely-labeled orientation changes, and identifies the graph
Lie algebra of any uniquely-labeled orientation of a complete graph with the free two-step
nilpotent Lie algebra `PaperLib.LieAlgebra.FreeTwoStepLie R α`:

1. **Digraph edge-reversal and relabeling operators (`namespace PaperLib.Digraph`)**:
   `PaperLib.Digraph.reverseArcLabel`, subset edge reversal `PaperLib.Digraph.reverseOn` and
   `PaperLib.Digraph.reverseOnLabel`, simultaneous label reversal
   `PaperLib.Digraph.reverseByLabel` and `PaperLib.Digraph.reverseByLabelLabel` via
   `PaperLib.Digraph.labelPairSet`, orientation preservation, and componentwise reduction
   (`PaperLib.Digraph.induce_connectedComponent_reverseByLabel_eq_or_reverseArc`).
2. **Lie-algebra orientation-reversal isomorphisms (`namespace PaperLib.LieAlgebra.GraphLie`)**:
   the general label sign-flip isomorphism `PaperLib.LieAlgebra.GraphLie.lieEquivOfEdgeSign` fixing
   `genVertex` and scaling `genLabel k` by `labelSign R S k ∈ {-1, 1}`, subset reversal
   `PaperLib.LieAlgebra.GraphLie.lieEquivReverseOn`, single-arc unique-label reversal
   `PaperLib.LieAlgebra.GraphLie.lieEquivReverseArc`, simultaneous label reversal
   `PaperLib.LieAlgebra.GraphLie.lieEquivReverseByLabel`, and orientation invariance
   (`PaperLib.LieAlgebra.GraphLie.lieEquivOfIsOrientationOf`,
   `PaperLib.LieAlgebra.GraphLie.lieEquivOfIsOrientationOfOfCardEq`).
3. **Free two-step nilpotent Lie algebras (`namespace PaperLib.LieAlgebra`)**:
   `PaperLib.LieAlgebra.FreeTwoStepLie R α`, canonical maps
   `PaperLib.LieAlgebra.FreeTwoStepLie.mk` and `PaperLib.LieAlgebra.FreeTwoStepLie.of`, universal
   property `PaperLib.LieAlgebra.FreeTwoStepLie.lift` and
   `PaperLib.LieAlgebra.FreeTwoStepLie.hom_ext`, complete-graph isomorphism
   `PaperLib.LieAlgebra.graphLieTopEquivFreeTwoStepLie`, and
   `PaperLib.LieAlgebra.FreeTwoStepLie.finrank_freeTwoStepLie`.
4. **Hypothesis sharpness**:
   `Fin 4` (`C₄`) counterexample
   `PaperLib.LieAlgebra.exists_fin_four_reverseArc_nonIso_of_shared_label`.

## Main definitions

* `PaperLib.Digraph.reverseArcLabel`, `PaperLib.Digraph.reverseOn`,
  `PaperLib.Digraph.reverseOnLabel`, `PaperLib.Digraph.labelPairSet`,
  `PaperLib.Digraph.reverseByLabel`, `PaperLib.Digraph.reverseByLabelLabel`
* `PaperLib.LieAlgebra.GraphLie.labelSign`, `PaperLib.LieAlgebra.GraphLie.lieEquivOfEdgeSign`,
  `PaperLib.LieAlgebra.GraphLie.lieEquivReverseOn`,
  `PaperLib.LieAlgebra.GraphLie.lieEquivReverseArc`,
  `PaperLib.LieAlgebra.GraphLie.lieEquivReverseByLabel`,
  `PaperLib.LieAlgebra.GraphLie.lieEquivOfIsOrientationOf`,
  `PaperLib.LieAlgebra.GraphLie.lieEquivOfIsOrientationOfOfCardEq`
* `PaperLib.LieAlgebra.FreeTwoStepLie`, `PaperLib.LieAlgebra.FreeTwoStepLie.mk`,
  `PaperLib.LieAlgebra.FreeTwoStepLie.of`, `PaperLib.LieAlgebra.FreeTwoStepLie.lift`,
  `PaperLib.LieAlgebra.graphLieTopEquivFreeTwoStepLie`

## Main results

* `PaperLib.Digraph.IsOriented.reverseOn`,
  `PaperLib.Digraph.toSimpleGraphInclusive_reverseOn`,
  `PaperLib.Digraph.IsOrientationOf.reverseOn`,
  `PaperLib.Digraph.induce_connectedComponent_reverseByLabel_eq_or_reverseArc`
* `PaperLib.LieAlgebra.GraphLie.arcLabel_injective_of_surjective_of_card_eq`
* `PaperLib.LieAlgebra.FreeTwoStepLie.lowerCentralSeries_two_eq_bot`,
  `PaperLib.LieAlgebra.FreeTwoStepLie.lift_unique`,
  `PaperLib.LieAlgebra.FreeTwoStepLie.finrank_freeTwoStepLie`
* `PaperLib.LieAlgebra.exists_fin_four_reverseArc_nonIso_of_shared_label`

## References

* S. G. Dani and M. G. Mainkar, *Anosov automorphisms on compact nilmanifolds associated with
  graphs*, Trans. Amer. Math. Soc. **357** (2005), 2235–2251,
  doi:10.1090/S0002-9947-04-03518-4.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York, 1972, doi:10.1007/978-1-4612-6398-2.
* C. Reutenauer, *Free Lie Algebras*, Clarendon Press, Oxford, 1993,
  doi:10.1093/oso/9780198536796.001.0001.
-/

public section
noncomputable section

/-! ### 1. Digraph edge-reversal and relabeling operators -/

namespace PaperLib.Digraph

open _root_.Digraph

section ReverseArcLabel
variable {V C : Type*}

/-- Edge-relabeling operator accompanying `Digraph.reverseArc a b`, swapping `c a b` and `c b a`. -/
def reverseArcLabel (c : V → V → C) (a b : V) : V → V → C :=
  let _ := Classical.propDecidable
  fun u v ↦ if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then c v u else c u v

/-- Definitional `if`-expansion of `Digraph.reverseArcLabel` given decidable vertex equality. -/
theorem reverseArcLabel_def [DecidableEq V] (c : V → V → C) (a b u v : V) :
    reverseArcLabel c a b u v = if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then c v u else c u v := by
  classical simp only [reverseArcLabel]; split_ifs <;> rfl

@[simp, grind =] theorem reverseArcLabel_left_right (c : V → V → C) (a b : V) :
    reverseArcLabel c a b a b = c b a := by classical simp [reverseArcLabel_def]

@[simp, grind =] theorem reverseArcLabel_right_left (c : V → V → C) (a b : V) :
    reverseArcLabel c a b b a = c a b := by classical simp [reverseArcLabel_def]

/-- Away from `(a, b)` and `(b, a)`, `reverseArcLabel c a b` agrees with `c`. -/
theorem reverseArcLabel_of_ne (c : V → V → C) {a b u v : V}
    (h₁ : ¬ (u = a ∧ v = b)) (h₂ : ¬ (u = b ∧ v = a)) : reverseArcLabel c a b u v = c u v := by
  classical simp [reverseArcLabel_def, h₁, h₂]

/-- `reverseArcLabel` is symmetric in `(a, b)`. -/
theorem reverseArcLabel_symm (c : V → V → C) (a b : V) :
    reverseArcLabel c b a = reverseArcLabel c a b := by
  classical ext u v; simp only [reverseArcLabel_def, or_comm]

/-- Reversing the degenerate pair `(a, a)` leaves every labeling unchanged. -/
@[simp] theorem reverseArcLabel_self (c : V → V → C) (a : V) : reverseArcLabel c a a = c := by
  classical ext u v; rw [reverseArcLabel_def]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rfl

/-- Applying `reverseArcLabel` twice to `(a, b)` recovers `c`. -/
@[simp] theorem reverseArcLabel_reverseArcLabel (c : V → V → C) (a b : V) :
    reverseArcLabel (reverseArcLabel c a b) a b = c := by
  ext u v; by_cases h₁ : u = a ∧ v = b
  · rcases h₁ with ⟨rfl, rfl⟩; simp
  · by_cases h₂ : u = b ∧ v = a
    · rcases h₂ with ⟨rfl, rfl⟩; simp
    · rw [reverseArcLabel_of_ne _ h₁ h₂, reverseArcLabel_of_ne _ h₁ h₂]
end ReverseArcLabel

section ReverseOn
variable {V C : Type*}

/-- Subset edge-reversal operator on `D`, swapping `(u, v)` and `(v, u)` for `s(u, v) ∈ S`. -/
def reverseOn (D : Digraph V) (S : Set (Sym2 V)) : Digraph V where
  Adj u v := let _ := Classical.propDecidable; if s(u, v) ∈ S then D.Adj v u else D.Adj u v

/-- Definitional characterization of `PaperLib.Digraph.reverseOn`. -/
theorem reverseOn_def (D : Digraph V) (S : Set (Sym2 V)) : reverseOn D S =
    ⟨fun u v ↦ let _ := Classical.propDecidable; if s(u, v) ∈ S then D.Adj v u else D.Adj u v⟩ :=
  by rfl

/-- Adjacency characterization for `reverseOn D S`. -/
@[simp, grind =] theorem reverseOn_adj (D : Digraph V) (S : Set (Sym2 V)) (u v : V) :
    (reverseOn D S).Adj u v ↔ (s(u, v) ∈ S ∧ D.Adj v u) ∨ (s(u, v) ∉ S ∧ D.Adj u v) := by
  classical change (if s(u, v) ∈ S then D.Adj v u else D.Adj u v) ↔ _
  by_cases h : s(u, v) ∈ S <;> simp [h]

/-- On `s(u, v) ∈ S`, adjacency in `reverseOn D S` reverses `(u, v)` to `(v, u)`. -/
theorem reverseOn_adj_of_mem (D : Digraph V) {S : Set (Sym2 V)} {u v : V} (h : s(u, v) ∈ S) :
    (reverseOn D S).Adj u v ↔ D.Adj v u := by simp [h]

/-- Outside `S`, adjacency in `reverseOn D S` agrees with `D`. -/
theorem reverseOn_adj_of_notMem (D : Digraph V) {S : Set (Sym2 V)} {u v : V} (h : s(u, v) ∉ S) :
    (reverseOn D S).Adj u v ↔ D.Adj u v := by simp [h]

@[simp] theorem reverseOn_empty (D : Digraph V) : reverseOn D ∅ = D := by ext u v; simp

@[simp] theorem reverseOn_univ (D : Digraph V) : reverseOn D Set.univ = D.reverse := by
  ext u v; simp

/-- Reversing the same subset `S` twice recovers `D`. -/
@[simp] theorem reverseOn_reverseOn (D : Digraph V) (S : Set (Sym2 V)) :
    reverseOn (reverseOn D S) S = D := by
  ext u v; by_cases h : s(u, v) ∈ S
  · have h' : s(v, u) ∈ S := Sym2.eq_swap ▸ h; simp [h, h']
  · simp [h]

/-- Reversing `{s(a, b)}` coincides with `D.reverseArc a b`. -/
theorem reverseOn_singleton (D : Digraph V) (a b : V) :
    reverseOn D {s(a, b)} = D.reverseArc a b := by
  ext u v; simp only [reverseOn_adj, Set.mem_singleton_iff, Sym2.eq_iff, reverseArc_adj]

/-- Subset edge reversal preserves the inclusive underlying simple graph. -/
@[simp] theorem toSimpleGraphInclusive_reverseOn (D : Digraph V) (S : Set (Sym2 V)) :
    (reverseOn D S).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext u v; simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  by_cases h : s(u, v) ∈ S
  · have h' : s(v, u) ∈ S := Sym2.eq_swap ▸ h; simp [h, h', or_comm]
  · have h' : s(v, u) ∉ S := Sym2.eq_swap ▸ h; simp [h, h']

/-- Subset edge reversal preserves and reflects looplessness. -/
@[simp] theorem isLoopless_reverseOn_iff {D : Digraph V} {S : Set (Sym2 V)} :
    (reverseOn D S).IsLoopless ↔ D.IsLoopless := by
  simp only [isLoopless_iff]; refine forall_congr' fun v ↦ not_congr ?_
  by_cases h : s(v, v) ∈ S <;> simp [h]

/-- Reversing any subset of unordered pairs in a loopless digraph yields a loopless digraph. -/
theorem IsLoopless.reverseOn {D : Digraph V} (h : D.IsLoopless) (S : Set (Sym2 V)) :
    (reverseOn D S).IsLoopless := isLoopless_reverseOn_iff.mpr h

/-- Subset edge reversal preserves and reflects asymmetry (`IsOriented`). -/
@[simp] theorem isOriented_reverseOn_iff {D : Digraph V} {S : Set (Sym2 V)} :
    (reverseOn D S).IsOriented ↔ D.IsOriented := by
  have forward : ∀ E : Digraph V, E.IsOriented → (reverseOn E S).IsOriented := by
    intro E hE u v huv hvu; rw [isOriented_iff] at hE
    by_cases h : s(u, v) ∈ S
    · exact hE ((reverseOn_adj_of_mem E h).mp huv)
        ((reverseOn_adj_of_mem E (Sym2.eq_swap ▸ h)).mp hvu)
    · exact hE ((reverseOn_adj_of_notMem E h).mp huv)
        ((reverseOn_adj_of_notMem E (Sym2.eq_swap ▸ h)).mp hvu)
  exact ⟨fun h ↦ by simpa using forward (reverseOn D S) h, forward D⟩

/-- Reversing any subset of unordered pairs in an oriented digraph yields an oriented digraph. -/
theorem IsOriented.reverseOn {D : Digraph V} (h : D.IsOriented) (S : Set (Sym2 V)) :
    (reverseOn D S).IsOriented := isOriented_reverseOn_iff.mpr h

/-- Subset edge reversal preserves and reflects being an orientation of `G`. -/
@[simp] theorem isOrientationOf_reverseOn_iff {D : Digraph V} {G : SimpleGraph V}
    {S : Set (Sym2 V)} : (reverseOn D S).IsOrientationOf G ↔ D.IsOrientationOf G := by
  simp [isOrientationOf_iff]

/-- Reversing any subset of unordered pairs in an orientation of `G` yields an orientation of
`G`. -/
theorem IsOrientationOf.reverseOn {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) (S : Set (Sym2 V)) : (reverseOn D S).IsOrientationOf G :=
  isOrientationOf_reverseOn_iff.mpr h

/-- Edge-relabeling operator accompanying `PaperLib.Digraph.reverseOn`, swapping `c u v` and
`c v u` on `s(u, v) ∈ S`. -/
def reverseOnLabel (c : V → V → C) (S : Set (Sym2 V)) : V → V → C :=
  let _ := Classical.propDecidable; fun u v ↦ if s(u, v) ∈ S then c v u else c u v

/-- Definitional `if`-expansion of `PaperLib.Digraph.reverseOnLabel` given decidable membership
in `S`. -/
theorem reverseOnLabel_def (c : V → V → C) (S : Set (Sym2 V)) [DecidablePred (· ∈ S)] (u v : V) :
    reverseOnLabel c S u v = if s(u, v) ∈ S then c v u else c u v := by
  classical simp only [reverseOnLabel]; split_ifs <;> rfl

/-- On `s(u, v) ∈ S`, `reverseOnLabel c S u v` evaluates to `c v u`. -/
theorem reverseOnLabel_of_mem (c : V → V → C) {S : Set (Sym2 V)} {u v : V} (h : s(u, v) ∈ S) :
    reverseOnLabel c S u v = c v u := by classical simp [reverseOnLabel_def, h]

/-- Outside `S`, `reverseOnLabel c S u v` evaluates to `c u v`. -/
theorem reverseOnLabel_of_notMem (c : V → V → C) {S : Set (Sym2 V)} {u v : V} (h : s(u, v) ∉ S) :
    reverseOnLabel c S u v = c u v := by classical simp [reverseOnLabel_def, h]

@[simp] theorem reverseOnLabel_empty (c : V → V → C) : reverseOnLabel c ∅ = c := by
  ext u v; exact reverseOnLabel_of_notMem c (Set.notMem_empty _)

@[simp] theorem reverseOnLabel_reverseOnLabel (c : V → V → C) (S : Set (Sym2 V)) :
    reverseOnLabel (reverseOnLabel c S) S = c := by
  ext u v; by_cases h : s(u, v) ∈ S
  · rw [reverseOnLabel_of_mem _ h, reverseOnLabel_of_mem _ (Sym2.eq_swap ▸ h)]
  · rw [reverseOnLabel_of_notMem _ h, reverseOnLabel_of_notMem _ h]

/-- Subset relabeling on `{s(a, b)}` coincides with `reverseArcLabel c a b`. -/
theorem reverseOnLabel_singleton (c : V → V → C) (a b : V) :
    reverseOnLabel c {s(a, b)} = reverseArcLabel c a b := by
  ext u v; by_cases h₁ : u = a ∧ v = b
  · rcases h₁ with ⟨rfl, rfl⟩; rw [reverseOnLabel_of_mem _ (by simp), reverseArcLabel_left_right]
  · by_cases h₂ : u = b ∧ v = a
    · rcases h₂ with ⟨rfl, rfl⟩; rw [reverseOnLabel_of_mem _ (by simp), reverseArcLabel_right_left]
    · rw [reverseOnLabel_of_notMem _ (by simp [h₁, h₂]), reverseArcLabel_of_ne _ h₁ h₂]
end ReverseOn

section ReverseByLabel
variable {V C : Type*}

/-- Set of unordered pairs `{u, v}` carrying at least one directed arc of `D` with label `k₀`. -/
def labelPairSet (D : Digraph V) (c : V → V → C) (k₀ : C) : Set (Sym2 V) :=
  {e | ∃ u v : V, s(u, v) = e ∧ D.Adj u v ∧ c u v = k₀}

/-- Definitional unfolding of `PaperLib.Digraph.labelPairSet`. -/
theorem labelPairSet_def (D : Digraph V) (c : V → V → C) (k₀ : C) :
    labelPairSet D c k₀ = {e | ∃ u v : V, s(u, v) = e ∧ D.Adj u v ∧ c u v = k₀} := by rfl

@[simp, grind =] theorem mk_mem_labelPairSet_iff (D : Digraph V) (c : V → V → C) (k₀ : C)
    (u v : V) :
    s(u, v) ∈ labelPairSet D c k₀ ↔ (D.Adj u v ∧ c u v = k₀) ∨ (D.Adj v u ∧ c v u = k₀) := by
  simp only [labelPairSet_def, Set.mem_ofPred_eq, Sym2.eq_iff]
  refine ⟨fun ⟨x, y, h, hadj, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inl ⟨hadj, hc⟩, .inr ⟨hadj, hc⟩]
  · rcases h with ⟨hadj, hc⟩ | ⟨hadj, hc⟩
    exacts [⟨u, v, .inl ⟨rfl, rfl⟩, hadj, hc⟩, ⟨v, u, .inr ⟨rfl, rfl⟩, hadj, hc⟩]

/-- In an oriented digraph, an arc `u → v` belongs to `labelPairSet D c k₀` iff `c u v = k₀`. -/
theorem IsOriented.mk_mem_labelPairSet_iff_of_adj {D : Digraph V} (hD : D.IsOriented)
    (c : V → V → C) (k₀ : C) {u v : V} (huv : D.Adj u v) :
    s(u, v) ∈ labelPairSet D c k₀ ↔ c u v = k₀ := by simp [huv, hD.not_adj_symm huv]

/-- Simultaneous label-reversal operator reversing every `{u, v}` carrying an arc of label `k₀`. -/
def reverseByLabel (D : Digraph V) (c : V → V → C) (k₀ : C) : Digraph V :=
  reverseOn D (labelPairSet D c k₀)

/-- Edge-relabeling operator accompanying `PaperLib.Digraph.reverseByLabel D c k₀`. -/
def reverseByLabelLabel (D : Digraph V) (c : V → V → C) (k₀ : C) : V → V → C :=
  reverseOnLabel c (labelPairSet D c k₀)

/-- Definitional unfolding of `PaperLib.Digraph.reverseByLabel` via
`PaperLib.Digraph.reverseOn`. -/
theorem reverseByLabel_def (D : Digraph V) (c : V → V → C) (k₀ : C) :
    reverseByLabel D c k₀ = reverseOn D (labelPairSet D c k₀) := by rfl

/-- Definitional unfolding of `PaperLib.Digraph.reverseByLabelLabel` via
`PaperLib.Digraph.reverseOnLabel`. -/
theorem reverseByLabelLabel_def (D : Digraph V) (c : V → V → C) (k₀ : C) :
    reverseByLabelLabel D c k₀ = reverseOnLabel c (labelPairSet D c k₀) := by rfl

@[simp] theorem toSimpleGraphInclusive_reverseByLabel (D : Digraph V) (c : V → V → C) (k₀ : C) :
    (reverseByLabel D c k₀).toSimpleGraphInclusive = D.toSimpleGraphInclusive :=
  toSimpleGraphInclusive_reverseOn D _

@[simp] theorem isLoopless_reverseByLabel_iff {D : Digraph V} {c : V → V → C} {k₀ : C} :
    (reverseByLabel D c k₀).IsLoopless ↔ D.IsLoopless := isLoopless_reverseOn_iff

/-- Simultaneous label reversal preserves looplessness. -/
theorem IsLoopless.reverseByLabel {D : Digraph V} (h : D.IsLoopless) (c : V → V → C) (k₀ : C) :
    (reverseByLabel D c k₀).IsLoopless := IsLoopless.reverseOn h _

@[simp] theorem isOriented_reverseByLabel_iff {D : Digraph V} {c : V → V → C} {k₀ : C} :
    (reverseByLabel D c k₀).IsOriented ↔ D.IsOriented := isOriented_reverseOn_iff

/-- Simultaneous label reversal preserves asymmetry (`IsOriented`). -/
theorem IsOriented.reverseByLabel {D : Digraph V} (h : D.IsOriented) (c : V → V → C) (k₀ : C) :
    (reverseByLabel D c k₀).IsOriented := IsOriented.reverseOn h _

@[simp] theorem isOrientationOf_reverseByLabel_iff {D : Digraph V} {G : SimpleGraph V}
    {c : V → V → C} {k₀ : C} :
    (reverseByLabel D c k₀).IsOrientationOf G ↔ D.IsOrientationOf G :=
  isOrientationOf_reverseOn_iff

/-- Simultaneous label reversal preserves being an orientation of `G`. -/
theorem IsOrientationOf.reverseByLabel {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) (c : V → V → C) (k₀ : C) :
    (reverseByLabel D c k₀).IsOrientationOf G := IsOrientationOf.reverseOn h _

/-- When `k₀` appears at most once per connected component of `D.toSimpleGraphInclusive`, the
restriction of `reverseByLabel D c k₀` to any connected component `K` is either unchanged or
obtained by reversing a single arc `a → b` in `K`. -/
theorem induce_connectedComponent_reverseByLabel_eq_or_reverseArc (D : Digraph V)
    (c : V → V → C) (k₀ : C)
    (hcomp : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = k₀ → c u₂ v₂ = k₀ →
      D.toSimpleGraphInclusive.Reachable u₁ u₂ → u₁ = u₂ ∧ v₁ = v₂)
    (K : D.toSimpleGraphInclusive.ConnectedComponent) :
    let S : Set V := {v | D.toSimpleGraphInclusive.connectedComponentMk v = K}
    (reverseByLabel D c k₀).induce S = D.induce S ∨
      ∃ a b : S, (D.induce S).Adj a b ∧ c a.1 b.1 = k₀ ∧
        (reverseByLabel D c k₀).induce S = (D.induce S).reverseArc a b := by
  intro S; by_cases hex : ∃ a b : S, D.Adj a.1 b.1 ∧ c a.1 b.1 = k₀
  · obtain ⟨a, b, hab, hcab⟩ := hex
    refine .inr ⟨a, b, induce_adj.mpr hab, hcab, Digraph.ext (funext₂ fun x y ↦ propext ?_)⟩
    simp only [induce_adj, reverseByLabel_def, reverseOn_adj, mk_mem_labelPairSet_iff,
      reverseArc_adj, Subtype.ext_iff]
    have hmem : ((D.Adj x.1 y.1 ∧ c x.1 y.1 = k₀) ∨ (D.Adj y.1 x.1 ∧ c y.1 x.1 = k₀)) ↔
        ((x.1 = a.1 ∧ y.1 = b.1) ∨ (x.1 = b.1 ∧ y.1 = a.1)) :=
      ⟨fun h ↦ h.elim
        (fun ⟨hxy, hcxy⟩ ↦ .inl (hcomp hxy hab hcxy hcab
          (SimpleGraph.ConnectedComponent.exact (x.2.trans a.2.symm))))
        (fun ⟨hyx, hcyx⟩ ↦
          let ⟨hya, hxb⟩ := hcomp hyx hab hcyx hcab
            (SimpleGraph.ConnectedComponent.exact (y.2.trans a.2.symm))
          .inr ⟨hxb, hya⟩),
        fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inl ⟨hx ▸ hy ▸ hab, hx ▸ hy ▸ hcab⟩)
          (fun ⟨hx, hy⟩ ↦ .inr ⟨hy ▸ hx ▸ hab, hy ▸ hx ▸ hcab⟩)⟩
    simp only [hmem]
  · refine .inl (Digraph.ext (funext₂ fun x y ↦ propext ?_))
    simp only [induce_adj, reverseByLabel_def]
    refine reverseOn_adj_of_notMem D ?_; rw [mk_mem_labelPairSet_iff]
    rintro (⟨hxy, hcxy⟩ | ⟨hyx, hcyx⟩); exacts [hex ⟨x, y, hxy, hcxy⟩, hex ⟨y, x, hyx, hcyx⟩]
end ReverseByLabel
end PaperLib.Digraph

/-! ### 2. Lie-algebra orientation-reversal isomorphisms -/

namespace PaperLib.LieAlgebra

open PaperLib.Digraph

private lemma map_lie_of_basis {R ι L₁ L₂ : Type*} [CommRing R] [LieRing L₁]
    [_root_.LieAlgebra R L₁] [LieRing L₂] [_root_.LieAlgebra R L₂]
    (b : Module.Basis ι R L₁) (f : L₁ →ₗ[R] L₂)
    (h : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆) (x y : L₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  let B₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₂ := LinearMap.mk₂ R (fun u v ↦ f ⁅u, v⁆)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  let B₂ : L₁ →ₗ[R] L₁ →ₗ[R] L₂ := LinearMap.mk₂ R (fun u v ↦ ⁅f u, f v⁆)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  exact DFunLike.congr_fun (DFunLike.congr_fun (b.ext fun i ↦ b.ext fun j ↦ h i j : B₁ = B₂) x) y

namespace GraphLie

section LabelSignEquiv

/-- Sign factor `-1` on labels `k ∈ S` and `1` on labels `k ∉ S`. -/
@[expose] def labelSign (R : Type*) {C : Type*} [Ring R] (S : Set C) (k : C) : R :=
  let _ := Classical.propDecidable; if k ∈ S then -1 else 1

/-- Definitional `if`-expansion of `GraphLie.labelSign` given decidable membership in `S`. -/
theorem labelSign_def (R : Type*) {C : Type*} [Ring R] (S : Set C) [DecidablePred (· ∈ S)]
    (k : C) : labelSign R S k = if k ∈ S then -1 else 1 := by
  classical simp only [labelSign]; split_ifs <;> rfl

@[simp, grind =] theorem labelSign_of_mem (R : Type*) {C : Type*} [Ring R] {S : Set C} {k : C}
    (hk : k ∈ S) : labelSign R S k = -1 := by classical simp [labelSign_def, hk]

@[simp, grind =] theorem labelSign_of_notMem (R : Type*) {C : Type*} [Ring R] {S : Set C} {k : C}
    (hk : k ∉ S) : labelSign R S k = 1 := by classical simp [labelSign_def, hk]

@[simp, grind =] theorem labelSign_mul_self (R : Type*) {C : Type*} [Ring R] (S : Set C) (k : C) :
    labelSign R S k * labelSign R S k = 1 := by by_cases hk : k ∈ S <;> simp [hk]

private def edgeSignLinearMap (R : Type*) {V C : Type*} [CommRing R]
    (D D' : Digraph V) (c c' : V → V → C) (S : Set C) : GraphLie R D c →ₗ[R] GraphLie R D' c' :=
  (basis R D c).constr R (Sum.elim (genVertex R D' c') fun k ↦ labelSign R S k • genLabel R D' c' k)

private lemma edgeSignLinearMap_genVertex (R : Type*) {V C : Type*} [CommRing R]
    (D D' : Digraph V) (c c' : V → V → C) (S : Set C) (v : V) :
    edgeSignLinearMap R D D' c c' S (genVertex R D c v) = genVertex R D' c' v := by
  rw [← basis_inl, edgeSignLinearMap, Module.Basis.constr_basis, Sum.elim_inl]

private lemma edgeSignLinearMap_genLabel (R : Type*) {V C : Type*} [CommRing R]
    (D D' : Digraph V) (c c' : V → V → C) (S : Set C) (k : C) :
    edgeSignLinearMap R D D' c c' S (genLabel R D c k) = labelSign R S k • genLabel R D' c' k := by
  rw [← basis_inr, edgeSignLinearMap, Module.Basis.constr_basis, Sum.elim_inr]

private lemma edgeSignLinearMap_comp_self (R : Type*) {V C : Type*} [CommRing R]
    (D D' : Digraph V) (c c' : V → V → C) (S : Set C) (x : GraphLie R D c) :
    edgeSignLinearMap R D' D c' c S (edgeSignLinearMap R D D' c c' S x) = x :=
  DFunLike.congr_fun ((basis R D c).ext fun i ↦ by
    rcases i with v | k <;> simp [edgeSignLinearMap_genVertex, edgeSignLinearMap_genLabel,
      smul_smul] :
    (edgeSignLinearMap R D' D c' c S).comp (edgeSignLinearMap R D D' c c' S) = LinearMap.id) x

/-- General label sign-flip `R`-Lie algebra isomorphism `GraphLie R D c ≃ₗ⁅R⁆ GraphLie R D' c'`
between two oriented digraphs sharing the same inclusive underlying simple graph, reversing every
arc of `D` with label in `S` and preserving every arc with label outside `S`. -/
def lieEquivOfEdgeSign (R : Type*) {V C : Type*} [CommRing R] {D D' : Digraph V} {c c' : V → V → C}
    (S : Set C) (hD : D.IsOriented) (hD' : D'.IsOriented)
    (hG : D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive)
    (hrev : ∀ ⦃u v : V⦄, D.Adj u v → c u v ∈ S → D'.Adj v u ∧ c' v u = c u v)
    (hpres : ∀ ⦃u v : V⦄, D.Adj u v → c u v ∉ S → D'.Adj u v ∧ c' u v = c u v) :
    GraphLie R D c ≃ₗ⁅R⁆ GraphLie R D' c' where
  toFun := edgeSignLinearMap R D D' c c' S
  invFun := edgeSignLinearMap R D' D c' c S
  left_inv := edgeSignLinearMap_comp_self R D D' c c' S
  right_inv := edgeSignLinearMap_comp_self R D' D c' c S
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' {x y} := map_lie_of_basis (basis R D c) (edgeSignLinearMap R D D' c c' S) (fun i j ↦ by
    rcases i with u | k₁ <;> rcases j with v | k₂
    · simp only [basis_inl, edgeSignLinearMap_genVertex]
      by_cases huv : D.Adj u v
      · rw [bracket_genVertex_genVertex_of_isOriented_adj hD huv, edgeSignLinearMap_genLabel]
        by_cases hk : c u v ∈ S
        · obtain ⟨hvu', hc'⟩ := hrev huv hk
          rw [labelSign_of_mem R hk, neg_one_smul,
            bracket_genVertex_genVertex_of_isOriented_rev hD' hvu', hc']
        · obtain ⟨huv', hc'⟩ := hpres huv hk
          rw [labelSign_of_notMem R hk, one_smul,
            bracket_genVertex_genVertex_of_isOriented_adj hD' huv', hc']
      · by_cases hvu : D.Adj v u
        · rw [bracket_genVertex_genVertex_of_isOriented_rev hD hvu, map_neg,
            edgeSignLinearMap_genLabel]
          by_cases hk : c v u ∈ S
          · obtain ⟨huv', hc'⟩ := hrev hvu hk
            rw [labelSign_of_mem R hk, neg_one_smul, neg_neg,
              bracket_genVertex_genVertex_of_isOriented_adj hD' huv', hc']
          · obtain ⟨hvu', hc'⟩ := hpres hvu hk
            rw [labelSign_of_notMem R hk, one_smul,
              bracket_genVertex_genVertex_of_isOriented_rev hD' hvu', hc']
        · have huv' : ¬ D'.Adj u v := fun h ↦
            ((hG ▸ ⟨hD'.isLoopless.ne_of_adj h, .inl h⟩ :
              D.toSimpleGraphInclusive.Adj u v).2).elim huv hvu
          have hvu' : ¬ D'.Adj v u := fun h ↦
            ((hG ▸ ⟨hD'.isLoopless.ne_of_adj h, .inl h⟩ :
              D.toSimpleGraphInclusive.Adj v u).2).elim hvu huv
          rw [bracket_genVertex_genVertex_of_not_adj huv hvu, map_zero,
            bracket_genVertex_genVertex_of_not_adj huv' hvu']
    · simp [edgeSignLinearMap_genVertex, edgeSignLinearMap_genLabel]
    · simp [edgeSignLinearMap_genVertex, edgeSignLinearMap_genLabel]
    · simp [edgeSignLinearMap_genLabel]) x y

section LieEquivOfEdgeSignLemmas
variable {R V C : Type*} [CommRing R] {D D' : Digraph V} {c c' : V → V → C} {S : Set C}
  (hD : D.IsOriented) (hD' : D'.IsOriented)
  (hG : D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive)
  (hrev : ∀ ⦃u v : V⦄, D.Adj u v → c u v ∈ S → D'.Adj v u ∧ c' v u = c u v)
  (hpres : ∀ ⦃u v : V⦄, D.Adj u v → c u v ∉ S → D'.Adj u v ∧ c' u v = c u v)

@[simp, grind =] theorem lieEquivOfEdgeSign_genVertex (v : V) :
    lieEquivOfEdgeSign R S hD hD' hG hrev hpres (genVertex R D c v) = genVertex R D' c' v := by
  exact edgeSignLinearMap_genVertex R D D' c c' S v

@[simp, grind =] theorem lieEquivOfEdgeSign_genLabel (k : C) :
    lieEquivOfEdgeSign R S hD hD' hG hrev hpres (genLabel R D c k) =
      labelSign R S k • genLabel R D' c' k := by exact edgeSignLinearMap_genLabel R D D' c c' S k

/-- Explicit `if`-form of `lieEquivOfEdgeSign_genLabel` under decidable membership in `S`. -/
theorem lieEquivOfEdgeSign_genLabel_ite [DecidablePred (· ∈ S)] (k : C) :
    lieEquivOfEdgeSign R S hD hD' hG hrev hpres (genLabel R D c k) =
      (if k ∈ S then (-1 : R) else 1) • genLabel R D' c' k := by
  rw [lieEquivOfEdgeSign_genLabel, labelSign_def]

@[simp, grind =] theorem lieEquivOfEdgeSign_symm_genVertex (v : V) :
    (lieEquivOfEdgeSign R S hD hD' hG hrev hpres).symm (genVertex R D' c' v) =
      genVertex R D c v := by exact edgeSignLinearMap_genVertex R D' D c' c S v

@[simp, grind =] theorem lieEquivOfEdgeSign_symm_genLabel (k : C) :
    (lieEquivOfEdgeSign R S hD hD' hG hrev hpres).symm (genLabel R D' c' k) =
      labelSign R S k • genLabel R D c k := by exact edgeSignLinearMap_genLabel R D' D c' c S k

@[simp, grind =] theorem lieEquivOfEdgeSign_vertex (x : V →₀ R) :
    lieEquivOfEdgeSign R S hD hD' hG hrev hpres (vertex R D c x) = vertex R D' c' x := by
  let f := (lieEquivOfEdgeSign R S hD hD' hG hrev hpres).toLinearMap.comp (vertexLinearMap R D c)
  have hf : f = vertexLinearMap R D' c' :=
    Finsupp.lhom_ext' fun v ↦ LinearMap.ext fun r ↦ by simp [f]
  simpa [f] using DFunLike.congr_fun hf x

@[simp, grind =] theorem lieEquivOfEdgeSign_vertexPart (x : GraphLie R D c) :
    (lieEquivOfEdgeSign R S hD hD' hG hrev hpres x).vertexPart = x.vertexPart := by
  let f := (lieEquivOfEdgeSign R S hD hD' hG hrev hpres).toLinearMap
  have hf : (vertexProj R D' c').comp f = vertexProj R D c :=
    (basis R D c).ext fun i ↦ by rcases i with v | k <;> simp [f]
  simpa [f] using DFunLike.congr_fun hf x

@[simp, grind =] theorem lieEquivOfEdgeSign_labelPart_apply (x : GraphLie R D c) (k : C) :
    (lieEquivOfEdgeSign R S hD hD' hG hrev hpres x).labelPart k =
      labelSign R S k * x.labelPart k := by
  let f := (lieEquivOfEdgeSign R S hD hD' hG hrev hpres).toLinearMap
  have hcomp : (Finsupp.lapply k).comp ((labelProj R D' c').comp f) =
      labelSign R S k • ((Finsupp.lapply k).comp (labelProj R D c)) := (basis R D c).ext fun i ↦ by
    rcases i with v | k'
    · simp [f]
    · by_cases hk : k' = k <;> simp [f, hk]
  simpa [f] using DFunLike.congr_fun hcomp x

/-- Decomposition of `lieEquivOfEdgeSign` on an arbitrary element `x : GraphLie R D c`. -/
theorem lieEquivOfEdgeSign_apply (x : GraphLie R D c) :
    lieEquivOfEdgeSign R S hD hD' hG hrev hpres x = vertex R D' c' x.vertexPart +
      label R D' c' (x.labelPart.sum fun k r ↦ Finsupp.single k (labelSign R S k * r)) := by
  ext
  · simp
  · simp only [lieEquivOfEdgeSign_labelPart_apply, add_labelPart, vertex_labelPart, zero_add,
      label_labelPart, Finsupp.sum_apply]
    rename_i k; rw [Finsupp.sum_eq_single k]
    · simp
    · intro k' _ hk'; exact Finsupp.single_eq_of_ne hk'.symm
    · simp
end LieEquivOfEdgeSignLemmas

/-- Subset-reversal `R`-Lie algebra isomorphism `GraphLie R D c ≃ₗ⁅R⁆ GraphLie R (reverseOn D E)
(reverseOnLabel c E)` whenever no reversed arc in `E` shares its label outside `E`. -/
def lieEquivReverseOn (R : Type*) {V C : Type*} [CommRing R] {D : Digraph V} {c : V → V → C}
    (E : Set (Sym2 V)) (hD : D.IsOriented)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ →
      s(u₁, v₁) ∈ E → s(u₂, v₂) ∉ E → c u₁ v₁ ≠ c u₂ v₂) :
    GraphLie R D c ≃ₗ⁅R⁆ GraphLie R (reverseOn D E) (reverseOnLabel c E) :=
  lieEquivOfEdgeSign R {k | ∃ u v : V, D.Adj u v ∧ s(u, v) ∈ E ∧ c u v = k}
    hD (IsOriented.reverseOn hD E) (toSimpleGraphInclusive_reverseOn D E)
    (fun u v huv ⟨_, _, hu₁v₁, hE₁, heq⟩ ↦
      let hE' : s(v, u) ∈ E := Sym2.eq_swap ▸ by_contra fun hnotE ↦ hdisj hu₁v₁ huv hE₁ hnotE heq
      ⟨(reverseOn_adj_of_mem D hE').mpr huv, reverseOnLabel_of_mem c hE'⟩)
    (fun u v huv hnotS ↦
      let hnotE : s(u, v) ∉ E := fun hE ↦ hnotS ⟨u, v, huv, hE, rfl⟩
      ⟨(reverseOn_adj_of_notMem D hnotE).mpr huv, reverseOnLabel_of_notMem c hnotE⟩)

@[simp, grind =] theorem lieEquivReverseOn_genVertex {R V C : Type*} [CommRing R] {D : Digraph V}
    {c : V → V → C} (E : Set (Sym2 V)) (hD : D.IsOriented)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ →
      s(u₁, v₁) ∈ E → s(u₂, v₂) ∉ E → c u₁ v₁ ≠ c u₂ v₂) (v : V) :
    lieEquivReverseOn R E hD hdisj (genVertex R D c v) =
      genVertex R (reverseOn D E) (reverseOnLabel c E) v :=
  lieEquivOfEdgeSign_genVertex _ _ _ _ _ v

@[simp, grind =] theorem lieEquivReverseOn_genLabel {R V C : Type*} [CommRing R] {D : Digraph V}
    {c : V → V → C} (E : Set (Sym2 V)) (hD : D.IsOriented)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ →
      s(u₁, v₁) ∈ E → s(u₂, v₂) ∉ E → c u₁ v₁ ≠ c u₂ v₂) (k : C) :
    lieEquivReverseOn R E hD hdisj (genLabel R D c k) =
      labelSign R {k | ∃ u v : V, D.Adj u v ∧ s(u, v) ∈ E ∧ c u v = k} k •
        genLabel R (reverseOn D E) (reverseOnLabel c E) k :=
  lieEquivOfEdgeSign_genLabel _ _ _ _ _ k

/-- **Single-edge unique-label reversal**: if `D` is oriented and `a → b` is the unique arc of `D`
carrying label `c a b`, reversing `a → b` yields `GraphLie R D c ≃ₗ⁅R⁆ GraphLie R (D.reverseArc a b)
(reverseArcLabel c a b)`. -/
def lieEquivReverseArc (R : Type*) {V C : Type*} [CommRing R] {D : Digraph V} {c : V → V → C}
    (hD : D.IsOriented) {a b : V} (hab : D.Adj a b)
    (huniq : ∀ u v : V, D.Adj u v → c u v = c a b → u = a ∧ v = b) :
    GraphLie R D c ≃ₗ⁅R⁆ GraphLie R (D.reverseArc a b) (reverseArcLabel c a b) :=
  lieEquivOfEdgeSign R {c a b} hD (hD.reverseArc a b) (D.toSimpleGraphInclusive_reverseArc a b)
    (fun u v huv hk ↦ by
      obtain ⟨rfl, rfl⟩ := huniq u v huv hk
      exact ⟨(D.reverseArc_adj_right_left u v).mpr huv, reverseArcLabel_right_left c u v⟩)
    (fun u v huv hk ↦
      let hne₁ : ¬ (u = a ∧ v = b) := fun ⟨hu, hv⟩ ↦ hk (hu ▸ hv ▸ rfl)
      let hne₂ : ¬ (u = b ∧ v = a) := fun ⟨hu, hv⟩ ↦ hD.not_adj_symm hab (hu ▸ hv ▸ huv)
      ⟨(D.reverseArc_adj_of_ne hne₁ hne₂).mpr huv, reverseArcLabel_of_ne c hne₁ hne₂⟩)

@[simp, grind =] theorem lieEquivReverseArc_genVertex {R V C : Type*} [CommRing R] {D : Digraph V}
    {c : V → V → C} (hD : D.IsOriented) {a b : V} (hab : D.Adj a b)
    (huniq : ∀ u v : V, D.Adj u v → c u v = c a b → u = a ∧ v = b) (v : V) :
    lieEquivReverseArc R hD hab huniq (genVertex R D c v) =
      genVertex R (D.reverseArc a b) (reverseArcLabel c a b) v :=
  lieEquivOfEdgeSign_genVertex _ _ _ _ _ v

@[simp, grind =] theorem lieEquivReverseArc_genLabel {R V C : Type*} [CommRing R] {D : Digraph V}
    {c : V → V → C} (hD : D.IsOriented) {a b : V} (hab : D.Adj a b)
    (huniq : ∀ u v : V, D.Adj u v → c u v = c a b → u = a ∧ v = b) (k : C) :
    lieEquivReverseArc R hD hab huniq (genLabel R D c k) = labelSign R {c a b} k •
      genLabel R (D.reverseArc a b) (reverseArcLabel c a b) k :=
  lieEquivOfEdgeSign_genLabel _ _ _ _ _ k

/-- **Simultaneous label reversal**: for any oriented digraph `D` and label `k₀ : C`, reversing all
pairs carrying an arc of label `k₀` yields an isomorphic Lie algebra unconditionally. -/
def lieEquivReverseByLabel (R : Type*) {V C : Type*} [CommRing R] {D : Digraph V}
    (hD : D.IsOriented) (c : V → V → C) (k₀ : C) :
    GraphLie R D c ≃ₗ⁅R⁆ GraphLie R (reverseByLabel D c k₀) (reverseByLabelLabel D c k₀) :=
  lieEquivOfEdgeSign R {k₀} hD (IsOriented.reverseByLabel hD c k₀)
    (toSimpleGraphInclusive_reverseByLabel D c k₀)
    (fun u v huv hk ↦
      let hmem : s(v, u) ∈ labelPairSet D c k₀ :=
        Sym2.eq_swap ▸ (IsOriented.mk_mem_labelPairSet_iff_of_adj hD c k₀ huv).mpr hk
      ⟨(reverseOn_adj_of_mem D hmem).mpr huv, reverseOnLabel_of_mem c hmem⟩)
    (fun u v huv hk ↦
      let hnot : s(u, v) ∉ labelPairSet D c k₀ :=
        fun hmem ↦ hk ((IsOriented.mk_mem_labelPairSet_iff_of_adj hD c k₀ huv).mp hmem)
      ⟨(reverseOn_adj_of_notMem D hnot).mpr huv, reverseOnLabel_of_notMem c hnot⟩)

@[simp, grind =] theorem lieEquivReverseByLabel_genVertex {R V C : Type*} [CommRing R]
    {D : Digraph V} (hD : D.IsOriented) (c : V → V → C) (k₀ : C) (v : V) :
    lieEquivReverseByLabel R hD c k₀ (genVertex R D c v) =
      genVertex R (reverseByLabel D c k₀) (reverseByLabelLabel D c k₀) v :=
  lieEquivOfEdgeSign_genVertex _ _ _ _ _ v

@[simp, grind =] theorem lieEquivReverseByLabel_genLabel {R V C : Type*} [CommRing R]
    {D : Digraph V} (hD : D.IsOriented) (c : V → V → C) (k₀ k : C) :
    lieEquivReverseByLabel R hD c k₀ (genLabel R D c k) = labelSign R {k₀} k •
      genLabel R (reverseByLabel D c k₀) (reverseByLabelLabel D c k₀) k :=
  lieEquivOfEdgeSign_genLabel _ _ _ _ _ k

/-- **Arbitrary orientation-change theorem for uniquely labeled graphs**: if `D` is oriented, `D'`
is any orientation of `D.toSimpleGraphInclusive`, `c` is injective on `D.arcSet`, and `c'` assigns
the same label as `c` to each undirected edge, then `GraphLie R D c ≃ₗ⁅R⁆ GraphLie R D' c'`. -/
def lieEquivOfIsOrientationOf (R : Type*) {V C : Type*} [CommRing R] {D D' : Digraph V}
    {c c' : V → V → C} (hD : D.IsOriented) (hD' : D'.IsOrientationOf D.toSimpleGraphInclusive)
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hc' : ∀ ⦃u v : V⦄, D'.Adj u v →
      (D.Adj u v ∧ c' u v = c u v) ∨ (D.Adj v u ∧ c' u v = c v u)) :
    GraphLie R D c ≃ₗ⁅R⁆ GraphLie R D' c' :=
  lieEquivOfEdgeSign R {k | ∃ u v : V, D.Adj u v ∧ D'.Adj v u ∧ c u v = k}
    hD hD'.isOriented hD'.toSimpleGraphInclusive_eq
    (fun u v huv ⟨u₁, v₁, hu₁v₁, hD'₁, heq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := hinj hu₁v₁ huv heq
      rcases hc' hD'₁ with ⟨hvu, _⟩ | ⟨_, hc'eq⟩
      exacts [(hD.not_adj_symm huv hvu).elim, ⟨hD'₁, hc'eq⟩])
    (fun u v huv hnotS ↦ by
      have hadjG : D.toSimpleGraphInclusive.Adj u v := ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩
      have hD'uv : D'.Adj u v :=
        (hD'.adj_or_adj_of_adj hadjG).resolve_right fun hD'vu ↦ hnotS ⟨u, v, huv, hD'vu, rfl⟩
      rcases hc' hD'uv with ⟨_, hc'eq⟩ | ⟨hvu, _⟩
      exacts [⟨hD'uv, hc'eq⟩, (hD.not_adj_symm huv hvu).elim])

@[simp, grind =] theorem lieEquivOfIsOrientationOf_genVertex {R V C : Type*} [CommRing R]
    {D D' : Digraph V} {c c' : V → V → C} (hD : D.IsOriented)
    (hD' : D'.IsOrientationOf D.toSimpleGraphInclusive)
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hc' : ∀ ⦃u v : V⦄, D'.Adj u v →
      (D.Adj u v ∧ c' u v = c u v) ∨ (D.Adj v u ∧ c' u v = c v u)) (v : V) :
    lieEquivOfIsOrientationOf R hD hD' hinj hc' (genVertex R D c v) = genVertex R D' c' v :=
  lieEquivOfEdgeSign_genVertex _ _ _ _ _ v

/-- On finite vertex and label types, a surjective edge-labeling `c` with
`Fintype.card C = D.arcCount` is automatically injective on `D.arcSet`. -/
theorem arcLabel_injective_of_surjective_of_card_eq {V C : Type*} [Fintype V] [Fintype C]
    {D : Digraph V} {c : V → V → C}
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (hcard : Fintype.card C = D.arcCount) :
    ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  classical
  let f : D.arcSet → C := fun p ↦ c p.1.1 p.1.2
  have hf_surj : Function.Surjective f := fun k ↦ by
    obtain ⟨u, v, huv, rfl⟩ := hsurj k; exact ⟨⟨(u, v), Digraph.mem_arcSet_iff.mpr huv⟩, rfl⟩
  have hcard_arc : Fintype.card D.arcSet = Fintype.card C := by
    rw [hcard, Digraph.arcCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hf_inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_arc⟩).1
  exact fun u₁ v₁ u₂ v₂ h₁ h₂ heq ↦ Prod.mk.inj (Subtype.ext_iff.mp
    (hf_inj (a₁ := ⟨(u₁, v₁), Digraph.mem_arcSet_iff.mpr h₁⟩)
      (a₂ := ⟨(u₂, v₂), Digraph.mem_arcSet_iff.mpr h₂⟩) heq))

/-- **Finite-type orientation-change theorem**: when `V` and `C` are finite, `c` is surjective onto
`C`, and `Fintype.card C = D.arcCount`, changing the orientation of any subset of edges of `D`
while keeping the undirected edge labels yields an isomorphic Lie algebra. -/
def lieEquivOfIsOrientationOfOfCardEq (R : Type*) {V C : Type*} [CommRing R] [Fintype V]
    [Fintype C] {D D' : Digraph V} {c c' : V → V → C} (hD : D.IsOriented)
    (hD' : D'.IsOrientationOf D.toSimpleGraphInclusive)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (hcard : Fintype.card C = D.arcCount)
    (hc' : ∀ ⦃u v : V⦄, D'.Adj u v →
      (D.Adj u v ∧ c' u v = c u v) ∨ (D.Adj v u ∧ c' u v = c v u)) :
    GraphLie R D c ≃ₗ⁅R⁆ GraphLie R D' c' :=
  lieEquivOfIsOrientationOf R hD hD' (arcLabel_injective_of_surjective_of_card_eq hsurj hcard) hc'

@[simp, grind =] theorem lieEquivOfIsOrientationOfOfCardEq_genVertex {R V C : Type*} [CommRing R]
    [Fintype V] [Fintype C] {D D' : Digraph V} {c c' : V → V → C} (hD : D.IsOriented)
    (hD' : D'.IsOrientationOf D.toSimpleGraphInclusive)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (hcard : Fintype.card C = D.arcCount)
    (hc' : ∀ ⦃u v : V⦄, D'.Adj u v →
      (D.Adj u v ∧ c' u v = c u v) ∨ (D.Adj v u ∧ c' u v = c v u)) (v : V) :
    lieEquivOfIsOrientationOfOfCardEq R hD hD' hsurj hcard hc' (genVertex R D c v) =
      genVertex R D' c' v := lieEquivOfIsOrientationOf_genVertex hD hD' _ hc' v
end LabelSignEquiv
end GraphLie

/-! ### 3. Free two-step nilpotent Lie algebras and complete-graph isomorphism -/

/-- The free two-step nilpotent Lie algebra on generators `α` over `R`, defined as the quotient of
`FreeLieAlgebra R α` by the second term of its lower central series. -/
abbrev FreeTwoStepLie (R α : Type*) [CommRing R] :=
  FreeLieAlgebra R α ⧸ LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2

namespace FreeTwoStepLie

section UniversalProperty
variable (R α : Type*) [CommRing R]

private abbrev twoStepIdeal : LieIdeal R (FreeLieAlgebra R α) :=
  LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2

/-- Canonical surjective Lie algebra projection `FreeLieAlgebra R α →ₗ⁅R⁆ FreeTwoStepLie R α`. -/
def mk : FreeLieAlgebra R α →ₗ⁅R⁆ FreeTwoStepLie R α := LieIdeal.mkQ (twoStepIdeal R α)

/-- Definitional characterization of `FreeTwoStepLie.mk`. -/
theorem mk_def : mk R α =
    LieIdeal.mkQ (LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2) :=
  by rfl

/-- `FreeTwoStepLie.mk R α` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R α) := LieIdeal.surjective_mkQ (twoStepIdeal R α)

@[simp, grind =] theorem ker_mk :
    (mk R α).ker = LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2 := by
  exact LieIdeal.mkQ_ker (twoStepIdeal R α)

variable {α} in
/-- Canonical generator map `α → FreeTwoStepLie R α` sending `a` to `mk R α (of R a)`. -/
def of (a : α) : FreeTwoStepLie R α := mk R α (FreeLieAlgebra.of R a)
variable {R α}
/-- Definitional characterization of `FreeTwoStepLie.of`. -/
theorem of_def (a : α) : of R a = mk R α (FreeLieAlgebra.of R a) := by rfl

@[simp, grind =] theorem mk_of (a : α) : mk R α (FreeLieAlgebra.of R a) = of R a := by rfl

private lemma lie_lie_mem_lowerCentralSeries_two {L : Type*} [LieRing L] [_root_.LieAlgebra R L]
    (x y z : L) : ⁅x, ⁅y, z⁆⁆ ∈ LieModule.lowerCentralSeries R L L 2 := by
  rw [LieModule.lowerCentralSeries_succ]
  refine LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ?_
  rw [LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)

/-- Every right-nested triple bracket vanishes in `FreeTwoStepLie R α`. -/
@[simp, grind =] theorem lie_lie_eq_zero' (x y z : FreeTwoStepLie R α) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  obtain ⟨x₀, rfl⟩ := mk_surjective R α x; obtain ⟨y₀, rfl⟩ := mk_surjective R α y
  obtain ⟨z₀, rfl⟩ := mk_surjective R α z
  rw [← LieHom.map_lie, ← LieHom.map_lie, mk_def, LieIdeal.mkQ_eq_zero]
  exact lie_lie_mem_lowerCentralSeries_two x₀ y₀ z₀

/-- Every left-nested triple bracket vanishes in `FreeTwoStepLie R α`. -/
theorem lie_lie_eq_zero (x y z : FreeTwoStepLie R α) : ⁅⁅x, y⁆, z⁆ = 0 := by
  rw [← lie_skew, lie_lie_eq_zero', neg_zero]

private lemma lowerCentralSeries_two_eq_bot_of_triple {L : Type*} [LieRing L]
    [_root_.LieAlgebra R L] (h : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    LieModule.lowerCentralSeries R L L 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]; intro x _ m hm
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm
  induction hm using Submodule.span_induction with
  | mem _ hmem => obtain ⟨a, -, b, -, rfl⟩ := hmem; exact h x a b
  | zero => exact lie_zero x
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [lie_smul, ha, smul_zero]

variable (R α) in
/-- The second term of the lower central series of `FreeTwoStepLie R α` vanishes. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (FreeTwoStepLie R α) (FreeTwoStepLie R α) 2 = ⊥ :=
  lowerCentralSeries_two_eq_bot_of_triple lie_lie_eq_zero'

/-- `FreeTwoStepLie R α` is a nilpotent Lie ring of step at most `2`. -/
instance instIsNilpotent : LieRing.IsNilpotent (FreeTwoStepLie R α) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨2, lowerCentralSeries_two_eq_bot R α⟩

private lemma lowerCentralSeries_two_le_ker {L M : Type*} [LieRing L] [_root_.LieAlgebra R L]
    [LieRing M] [_root_.LieAlgebra R M] (F : L →ₗ⁅R⁆ M) (hM : ∀ x y z : M, ⁅x, ⁅y, z⁆⁆ = 0) :
    LieModule.lowerCentralSeries R L L 2 ≤ F.ker := by
  have h1 : ∀ x : M, ∀ u ∈ LieModule.lowerCentralSeries R L L 1, ⁅x, F u⁆ = 0 := fun x u hu ↦ by
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    induction hu using Submodule.span_induction with
    | mem _ hm => obtain ⟨a, -, b, -, rfl⟩ := hm; rw [LieHom.map_lie]; exact hM x (F a) (F b)
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span', LieHom.ker_toSubmodule, Submodule.span_le]
  rintro _ ⟨w, -, u, hu, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LieHom.coe_toLinearMap, LieHom.map_lie]
  exact h1 (F w) u hu

variable (R) in
/-- Universal property of `FreeTwoStepLie R α`: any map `f : α → L` into a two-step nilpotent
`R`-Lie algebra `L` (`∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0`) lifts to `FreeTwoStepLie R α →ₗ⁅R⁆ L`. -/
def lift {L : Type*} [LieRing L] [_root_.LieAlgebra R L] (f : α → L)
    (hL : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) : FreeTwoStepLie R α →ₗ⁅R⁆ L :=
  LieIdeal.liftQ (twoStepIdeal R α) (FreeLieAlgebra.lift R f)
    (lowerCentralSeries_two_le_ker (FreeLieAlgebra.lift R f) hL)

@[simp] theorem lift_comp_mk {L : Type*} [LieRing L] [_root_.LieAlgebra R L] (f : α → L)
    (hL : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    (lift R f hL).comp (mk R α) = FreeLieAlgebra.lift R f := by
  exact LieIdeal.liftQ_mkQ (twoStepIdeal R α) _ _

@[simp] theorem lift_mk_apply {L : Type*} [LieRing L] [_root_.LieAlgebra R L] (f : α → L)
    (hL : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (x : FreeLieAlgebra R α) :
    lift R f hL (mk R α x) = FreeLieAlgebra.lift R f x := LieHom.congr_fun (lift_comp_mk f hL) x

@[simp, grind =] theorem lift_of_apply {L : Type*} [LieRing L] [_root_.LieAlgebra R L] (f : α → L)
    (hL : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (a : α) :
    lift R f hL (of R a) = f a := by rw [of_def, lift_mk_apply, FreeLieAlgebra.lift_of_apply]

/-- Two Lie homomorphisms out of `FreeTwoStepLie R α` are equal if they agree on `of R a`. -/
@[ext] theorem hom_ext {L : Type*} [LieRing L] [_root_.LieAlgebra R L]
    {g₁ g₂ : FreeTwoStepLie R α →ₗ⁅R⁆ L} (h : ∀ a : α, g₁ (of R a) = g₂ (of R a)) : g₁ = g₂ := by
  have hcomp : g₁.comp (mk R α) = g₂.comp (mk R α) :=
    FreeLieAlgebra.hom_ext fun a ↦ by simpa only [LieHom.comp_apply, mk_of] using h a
  exact LieIdeal.lieHom_qext (twoStepIdeal R α) fun x₀ ↦ LieHom.congr_fun hcomp x₀

/-- Uniqueness of `FreeTwoStepLie.lift`. -/
theorem lift_unique {L : Type*} [LieRing L] [_root_.LieAlgebra R L] (f : α → L)
    (hL : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (g : FreeTwoStepLie R α →ₗ⁅R⁆ L)
    (hg : ∀ a : α, g (of R a) = f a) : g = lift R f hL :=
  hom_ext fun a ↦ by rw [hg a, lift_of_apply]
end UniversalProperty
end FreeTwoStepLie

section CompleteGraphIso

private def chosenArcOfLabel {V C : Type*} {D : Digraph V} {c : V → V → C}
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (k : C) : V × V :=
  (Classical.choose (hsurj k), Classical.choose (Classical.choose_spec (hsurj k)))

private lemma chosenArcOfLabel_spec {V C : Type*} {D : Digraph V} {c : V → V → C}
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (k : C) :
    D.Adj (chosenArcOfLabel hsurj k).1 (chosenArcOfLabel hsurj k).2 ∧
      c (chosenArcOfLabel hsurj k).1 (chosenArcOfLabel hsurj k).2 = k :=
  Classical.choose_spec (Classical.choose_spec (hsurj k))

private lemma chosenArcOfLabel_eq {V C : Type*} {D : Digraph V} {c : V → V → C}
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) {u v : V} (huv : D.Adj u v) :
    chosenArcOfLabel hsurj (c u v) = (u, v) :=
  let ⟨h1, h2⟩ := hinj (chosenArcOfLabel_spec hsurj (c u v)).1 huv
    (chosenArcOfLabel_spec hsurj (c u v)).2
  Prod.ext h1 h2

private def topGraphToFreeLinearMap (R : Type*) {V C : Type*} [CommRing R] (D : Digraph V)
    (c : V → V → C) (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) :
    GraphLie R D c →ₗ[R] FreeTwoStepLie R V :=
  (GraphLie.basis R D c).constr R (Sum.elim (FreeTwoStepLie.of R) fun k ↦
    ⁅FreeTwoStepLie.of R (chosenArcOfLabel hsurj k).1,
      FreeTwoStepLie.of R (chosenArcOfLabel hsurj k).2⁆)

private lemma topGraphToFreeLinearMap_genVertex (R : Type*) {V C : Type*} [CommRing R]
    (D : Digraph V) (c : V → V → C) (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (v : V) :
    topGraphToFreeLinearMap R D c hsurj (GraphLie.genVertex R D c v) = FreeTwoStepLie.of R v := by
  rw [← GraphLie.basis_inl, topGraphToFreeLinearMap, Module.Basis.constr_basis, Sum.elim_inl]

private lemma topGraphToFreeLinearMap_genLabel (R : Type*) {V C : Type*} [CommRing R]
    (D : Digraph V) (c : V → V → C) (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (k : C) :
    topGraphToFreeLinearMap R D c hsurj (GraphLie.genLabel R D c k) =
      ⁅FreeTwoStepLie.of R (chosenArcOfLabel hsurj k).1,
        FreeTwoStepLie.of R (chosenArcOfLabel hsurj k).2⁆ := by
  rw [← GraphLie.basis_inr, topGraphToFreeLinearMap, Module.Basis.constr_basis, Sum.elim_inr]

/-- **Complete-graph realization of the free two-step nilpotent Lie algebra**: for any orientation
`D` of `⊤ : SimpleGraph V` and any edge labeling `c : V → V → C` injective on `D.arcSet` and
surjective onto `C`, `GraphLie R D c ≃ₗ⁅R⁆ FreeTwoStepLie R V`, sending
`genVertex v ↦ FreeTwoStepLie.of R v` and `genLabel (c u v) ↦ ⁅of R u, of R v⁆` for `D.Adj u v`. -/
def graphLieTopEquivFreeTwoStepLie (R : Type*) {V C : Type*} [CommRing R] {D : Digraph V}
    {c : V → V → C} (hD : D.IsOrientationOf (⊤ : SimpleGraph V))
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) :
    GraphLie R D c ≃ₗ⁅R⁆ FreeTwoStepLie R V :=
  let φ : GraphLie R D c →ₗ⁅R⁆ FreeTwoStepLie R V :=
    { topGraphToFreeLinearMap R D c hsurj with
      map_lie' := fun {x y} ↦
        map_lie_of_basis (GraphLie.basis R D c) (topGraphToFreeLinearMap R D c hsurj) (fun i j ↦ by
          rcases i with u | k₁ <;> rcases j with v | k₂
          · simp only [GraphLie.basis_inl, topGraphToFreeLinearMap_genVertex]
            by_cases heq : u = v
            · subst heq; simp
            · rcases hD.adj_or_adj_of_adj (by simpa using heq) with huv | hvu
              · rw [GraphLie.bracket_genVertex_genVertex_of_isOriented_adj hD.isOriented huv,
                  topGraphToFreeLinearMap_genLabel, chosenArcOfLabel_eq hinj hsurj huv]
              · rw [GraphLie.bracket_genVertex_genVertex_of_isOriented_rev hD.isOriented hvu,
                  map_neg, topGraphToFreeLinearMap_genLabel, chosenArcOfLabel_eq hinj hsurj hvu,
                  lie_skew]
          · simp [topGraphToFreeLinearMap_genLabel]
          · simp [topGraphToFreeLinearMap_genLabel]
          · simp [topGraphToFreeLinearMap_genLabel]) x y }
  let ψ : FreeTwoStepLie R V →ₗ⁅R⁆ GraphLie R D c :=
    FreeTwoStepLie.lift R (GraphLie.genVertex R D c) GraphLie.lie_lie_eq_zero'
  { φ with
    invFun := ψ
    left_inv := fun x ↦ DFunLike.congr_fun ((GraphLie.basis R D c).ext fun i ↦ by
      rcases i with v | k
      · change ψ (topGraphToFreeLinearMap R D c hsurj (GraphLie.basis R D c (Sum.inl v))) = _
        simp [topGraphToFreeLinearMap_genVertex, ψ]
      · change ψ (topGraphToFreeLinearMap R D c hsurj (GraphLie.basis R D c (Sum.inr k))) = _
        have hspec := chosenArcOfLabel_spec hsurj k
        simp only [GraphLie.basis_inr, topGraphToFreeLinearMap_genLabel, LieHom.map_lie,
          FreeTwoStepLie.lift_of_apply, ψ]
        rw [GraphLie.bracket_genVertex_genVertex_of_isOriented_adj hD.isOriented hspec.1, hspec.2]
        rfl : ψ.toLinearMap.comp φ.toLinearMap = LinearMap.id) x
    right_inv := fun y ↦ LieHom.congr_fun (FreeTwoStepLie.hom_ext fun v ↦ by
      change topGraphToFreeLinearMap R D c hsurj (ψ (FreeTwoStepLie.of R v)) = FreeTwoStepLie.of R v
      simp [topGraphToFreeLinearMap_genVertex, ψ] : φ.comp ψ = LieHom.id) y }

@[simp, grind =] theorem graphLieTopEquivFreeTwoStepLie_genVertex {R V C : Type*} [CommRing R]
    {D : Digraph V} {c : V → V → C} (hD : D.IsOrientationOf (⊤ : SimpleGraph V))
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (v : V) :
    graphLieTopEquivFreeTwoStepLie R hD hinj hsurj (GraphLie.genVertex R D c v) =
      FreeTwoStepLie.of R v := by exact topGraphToFreeLinearMap_genVertex R D c hsurj v

/-- On an arc `u → v` of `D`, `graphLieTopEquivFreeTwoStepLie` sends `genLabel (c u v)` to
`⁅of R u, of R v⁆`. -/
theorem graphLieTopEquivFreeTwoStepLie_genLabel_of_adj {R V C : Type*} [CommRing R]
    {D : Digraph V} {c : V → V → C} (hD : D.IsOrientationOf (⊤ : SimpleGraph V))
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) {u v : V} (huv : D.Adj u v) :
    graphLieTopEquivFreeTwoStepLie R hD hinj hsurj (GraphLie.genLabel R D c (c u v)) =
      ⁅FreeTwoStepLie.of R u, FreeTwoStepLie.of R v⁆ := by
  rw [← GraphLie.bracket_genVertex_genVertex_of_isOriented_adj hD.isOriented huv,
    LieEquiv.map_lie, graphLieTopEquivFreeTwoStepLie_genVertex,
    graphLieTopEquivFreeTwoStepLie_genVertex]

@[simp, grind =] theorem graphLieTopEquivFreeTwoStepLie_symm_of {R V C : Type*} [CommRing R]
    {D : Digraph V} {c : V → V → C} (hD : D.IsOrientationOf (⊤ : SimpleGraph V))
    (hinj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂)
    (hsurj : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) (v : V) :
    (graphLieTopEquivFreeTwoStepLie R hD hinj hsurj).symm (FreeTwoStepLie.of R v) =
      GraphLie.genVertex R D c v := by
  exact FreeTwoStepLie.lift_of_apply (R := R) (GraphLie.genVertex R D c) GraphLie.lie_lie_eq_zero' v

namespace FreeTwoStepLie

private lemma exists_top_graphLie_or_finsupp_equiv (R α : Type*) [CommRing R] :
    (∃ (D : Digraph α) (c : α → α → D.arcSet),
      D.IsOrientationOf (⊤ : SimpleGraph α) ∧
        Nonempty (GraphLie R D c ≃ₗ⁅R⁆ FreeTwoStepLie R α)) ∨
      (Subsingleton α ∧ Nonempty (FreeTwoStepLie R α ≃ₗ[R] (α →₀ R))) := by
  classical
  by_cases hα : Nontrivial α
  · obtain ⟨D, hD⟩ := (⊤ : SimpleGraph α).exists_isOrientationOf
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    have harc_ne : D.arcSet.Nonempty := by
      rcases hD.adj_or_adj_of_adj (by simpa using hxy) with h | h
      exacts [⟨(x, y), Digraph.mem_arcSet_iff.mpr h⟩, ⟨(y, x), Digraph.mem_arcSet_iff.mpr h⟩]
    let c : α → α → D.arcSet := fun u v ↦
      if h : D.Adj u v then ⟨(u, v), Digraph.mem_arcSet_iff.mpr h⟩
      else ⟨harc_ne.some, harc_ne.some_mem⟩
    exact .inl ⟨D, c, hD, ⟨graphLieTopEquivFreeTwoStepLie R hD
      (fun _ _ _ _ h₁ h₂ heq ↦ by simpa [c, h₁, h₂] using heq)
      (fun ⟨⟨u, v⟩, hk⟩ ↦ ⟨u, v, Digraph.mem_arcSet_iff.mp hk,
        by simp [c, Digraph.mem_arcSet_iff.mp hk]⟩)⟩⟩
  · have hsub : Subsingleton α := not_nontrivial_iff_subsingleton.mp hα
    refine .inr ⟨hsub, ?_⟩
    let φ : FreeTwoStepLie R α →ₗ[R] (α →₀ R) :=
      (GraphLie.vertexProj R (⊥ : Digraph α) (fun _ _ ↦ ())).comp
        (lift R (GraphLie.genVertex R ⊥ fun _ _ ↦ ()) GraphLie.lie_lie_eq_zero').toLinearMap
    let ψ : (α →₀ R) →ₗ[R] FreeTwoStepLie R α :=
      Finsupp.lsum R fun a ↦ LinearMap.toSpanSingleton R (FreeTwoStepLie R α) (of R a)
    have hφ_of : ∀ a : α, φ (of R a) = Finsupp.single a 1 := fun a ↦ by simp [φ]
    have hψ_single : ∀ (a : α) (r : R), ψ (Finsupp.single a r) = r • of R a := fun _ _ ↦ by simp [ψ]
    have hright : φ.comp ψ = LinearMap.id := Finsupp.lhom_ext' fun a ↦ LinearMap.ext fun r ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, hψ_single, map_smul,
        hφ_of, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
    have hclosed : ∀ u ∈ Submodule.span R (Set.range (of R (α := α))),
        ∀ v ∈ Submodule.span R (Set.range (of R (α := α))), ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
      induction hu using Submodule.span_induction with
      | mem _ hmu =>
        obtain ⟨a, rfl⟩ := hmu
        suffices hrev : ⁅v, of R a⁆ = 0 by rw [← lie_skew, hrev, neg_zero]
        induction hv using Submodule.span_induction with
        | mem _ hmv => obtain ⟨b, rfl⟩ := hmv; rw [Subsingleton.elim b a, lie_self]
        | zero => rw [zero_lie]
        | add _ _ _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [smul_lie, h1, smul_zero]
      | zero => rw [zero_lie]
      | add _ _ _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
      | smul _ _ _ h1 => rw [smul_lie, h1, smul_zero]
    let S : LieSubalgebra R (FreeTwoStepLie R α) :=
      { Submodule.span R (Set.range (of R (α := α))) with
        lie_mem' := fun {u v} hu hv ↦ by rw [hclosed u hu v hv]; exact Submodule.zero_mem _ }
    have hS_top : S = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      let sec : FreeTwoStepLie R α →ₗ⁅R⁆ S :=
        lift R (fun a ↦ ⟨of R a, Submodule.subset_span ⟨a, rfl⟩⟩) fun x y z ↦
          Subtype.ext (lie_lie_eq_zero' x.1 y.1 z.1)
      have hx : (sec x : FreeTwoStepLie R α) = x :=
        LieHom.congr_fun (hom_ext fun a ↦ by simp [sec] : S.incl.comp sec = LieHom.id) x
      exact hx ▸ (sec x).2
    have hleft : ∀ y : FreeTwoStepLie R α, ψ (φ y) = y := fun y ↦ by
      have hy : y ∈ Submodule.span R (Set.range (of R (α := α))) := by
        change y ∈ (S : Set (FreeTwoStepLie R α)); rw [hS_top]; trivial
      induction hy using Submodule.span_induction with
      | mem _ hm => obtain ⟨a, rfl⟩ := hm; simp [hφ_of, hψ_single]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
      | smul _ _ _ h1 => rw [map_smul, map_smul, h1]
    exact ⟨{ φ with invFun := ψ, left_inv := hleft, right_inv := DFunLike.congr_fun hright }⟩

/-- `FreeTwoStepLie R α` is a free `R`-module for every commutative ring `R` and generator type
`α`. -/
instance instModuleFree (R α : Type*) [CommRing R] : Module.Free R (FreeTwoStepLie R α) := by
  rcases exists_top_graphLie_or_finsupp_equiv R α with ⟨_, _, -, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩
  exacts [Module.Free.of_equiv e.toLinearEquiv, Module.Free.of_equiv e.symm]

/-- `FreeTwoStepLie R α` is finitely generated over `R` whenever `α` is finite. -/
instance instModuleFinite (R α : Type*) [CommRing R] [Finite α] :
    Module.Finite R (FreeTwoStepLie R α) := by
  rcases exists_top_graphLie_or_finsupp_equiv R α with ⟨_, _, -, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩
  exacts [Module.Finite.equiv e.toLinearEquiv, Module.Finite.equiv e.symm]

/-- Over any commutative ring satisfying the strong rank condition and any finite generator type
`α`, the rank of `FreeTwoStepLie R α` is `Fintype.card α + (Fintype.card α).choose 2`. -/
@[simp] theorem finrank_freeTwoStepLie (R α : Type*) [CommRing R] [StrongRankCondition R]
    [Fintype α] :
    Module.finrank R (FreeTwoStepLie R α) = Fintype.card α + (Fintype.card α).choose 2 := by
  classical
  rcases exists_top_graphLie_or_finsupp_equiv R α with ⟨D, c, hD, ⟨e⟩⟩ | ⟨hsub, ⟨e⟩⟩
  · rw [← e.toLinearEquiv.finrank_eq, GraphLie.finrank_graphLie]; congr 1
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Digraph.arcCount_def,
      hD.arcCount_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  · have hle : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [e.finrank_eq, Module.finrank_finsupp_self, Nat.choose_eq_zero_of_lt (by omega), add_zero]
end FreeTwoStepLie
end CompleteGraphIso

/-! ### 4. Concrete intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

private def tournamentFin3 : Digraph (Fin 3) where Adj u v := u < v

private instance : DecidableRel tournamentFin3.Adj := fun u v ↦ inferInstanceAs (Decidable (u < v))

private def uniqueLabelFin3 : Fin 3 → Fin 3 → Fin 3 :=
  fun u v ↦ if s(u, v) = s(0, 1) then 0 else if s(u, v) = s(0, 2) then 1 else 2

private lemma isOrientationOf_tournamentFin3 :
    tournamentFin3.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨by ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
    tournamentFin3, iff_false, not_and]; exact lt_asymm, ?_⟩
  ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
    SimpleGraph.top_adj, tournamentFin3]
  exact ⟨fun h ↦ h.elim ne_of_lt (ne_of_gt ·), lt_or_gt_of_ne⟩

/-- Concrete non-vacuity witness on `Fin 3` (`K₃`): the transitive orientation `0 → 1, 0 → 2,
1 → 2` of `⊤ : SimpleGraph (Fin 3)` with `3` distinct edge labels in `Fin 3` and the single-arc
reversed orientation `0 → 1, 2 → 1, 0 → 2` (`D.reverseArc 1 2`) are distinct orientations of `K₃`
whose graph Lie algebras over `ℚ` are isomorphic both to each other and to
`FreeTwoStepLie ℚ (Fin 3)`, which is non-abelian of `ℚ`-dimension `6`. -/
private theorem exists_fin_three_orientation_and_freeTwoStepLie_witness :
    ∃ (D D' : Digraph (Fin 3)) (c c' : Fin 3 → Fin 3 → Fin 3),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      D'.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      D ≠ D' ∧ D'.Adj 0 1 ∧ D'.Adj 2 1 ∧ D'.Adj 0 2 ∧
      Nonempty (GraphLie ℚ D c ≃ₗ⁅ℚ⁆ GraphLie ℚ D' c') ∧
      Nonempty (GraphLie ℚ D c ≃ₗ⁅ℚ⁆ FreeTwoStepLie ℚ (Fin 3)) ∧
      Nonempty (GraphLie ℚ D' c' ≃ₗ⁅ℚ⁆ FreeTwoStepLie ℚ (Fin 3)) ∧
      ¬ IsLieAbelian (FreeTwoStepLie ℚ (Fin 3)) ∧
      Module.finrank ℚ (FreeTwoStepLie ℚ (Fin 3)) = 6 := by
  let D := tournamentFin3; let c := uniqueLabelFin3
  let D' := D.reverseArc 1 2; let c' := reverseArcLabel c 1 2
  have hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := isOrientationOf_tournamentFin3
  have h12 : D.Adj 1 2 := by decide
  have hne : D ≠ D' := fun heq ↦ by
    have h := h12; rw [heq] at h
    exact hD.isOriented.not_adj_symm h12 ((Digraph.reverseArc_adj_left_right D 1 2).mp h)
  have hinj : ∀ ⦃u₁ v₁ u₂ v₂ : Fin 3⦄, D.Adj u₁ v₁ → D.Adj u₂ v₂ → c u₁ v₁ = c u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    change ∀ ⦃u₁ v₁ u₂ v₂ : Fin 3⦄, u₁ < v₁ → u₂ < v₂ →
      uniqueLabelFin3 u₁ v₁ = uniqueLabelFin3 u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂; decide
  have hsurj : ∀ k : Fin 3, ∃ u v : Fin 3, D.Adj u v ∧ c u v = k := fun k ↦ by
    fin_cases k; exacts [⟨0, 1, by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩,
      ⟨1, 2, by decide, by decide⟩]
  let eDD' := GraphLie.lieEquivReverseArc ℚ hD.isOriented h12 fun u v huv hc ↦ hinj huv h12 hc
  let eDF := graphLieTopEquivFreeTwoStepLie ℚ hD hinj hsurj
  have hnonab : ¬ IsLieAbelian (FreeTwoStepLie ℚ (Fin 3)) := fun _ ↦ by
    have hbr : ⁅GraphLie.genVertex ℚ D c 0, GraphLie.genVertex ℚ D c 1⁆ ≠ 0 := by
      rw [GraphLie.bracket_genVertex_genVertex_of_isOriented_adj hD.isOriented (by decide)]
      exact GraphLie.genLabel_ne_zero (c 0 1)
    have hz : eDF ⁅GraphLie.genVertex ℚ D c 0, GraphLie.genVertex ℚ D c 1⁆ = 0 := by
      rw [eDF.map_lie]; exact trivial_lie_zero _ _ _ _
    exact hbr (eDF.injective (hz.trans (map_zero eDF).symm))
  refine ⟨D, D', c, c', hD, hD.reverseArc 1 2, hne, by decide, by decide, by decide,
    ⟨eDD'⟩, ⟨eDF⟩, ⟨eDD'.symm.trans eDF⟩, hnonab, ?_⟩
  rw [FreeTwoStepLie.finrank_freeTwoStepLie]; decide

private def cycleFin4 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

private instance : DecidableRel cycleFin4.Adj := fun u v ↦ inferInstanceAs (Decidable
  ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))

/-- Hypothesis-sharpness counterexample on `Fin 4` (`C₄`): in the directed `4`-cycle
`0 → 1 → 2 → 3 → 0` with a single shared label in `Unit`, reversing the single arc `3 → 0` yields a
digraph whose `ℚ`-graph Lie algebra is **not** isomorphic to the original, showing that the
unique-label hypothesis in `GraphLie.lieEquivReverseArc` cannot be omitted. -/
theorem exists_fin_four_reverseArc_nonIso_of_shared_label :
    ∃ (D : Digraph (Fin 4)) (c : Fin 4 → Fin 4 → Unit),
      D.IsOriented ∧ D.Adj 3 0 ∧
      IsEmpty (GraphLie ℚ D c ≃ₗ⁅ℚ⁆
        GraphLie ℚ (D.reverseArc 3 0) (reverseArcLabel c 3 0)) := by
  let D := cycleFin4; let c : Fin 4 → Fin 4 → Unit := fun _ _ ↦ ()
  let D' := D.reverseArc 3 0; let c' := reverseArcLabel c 3 0
  have hD : D.IsOriented := by
    change ∀ ⦃u v : Fin 4⦄, cycleFin4.Adj u v → ¬ cycleFin4.Adj v u; decide
  refine ⟨D, c, hD, by decide, ⟨fun e ↦ ?_⟩⟩
  let w₁ : GraphLie ℚ D c := GraphLie.genVertex ℚ D c 0 + GraphLie.genVertex ℚ D c 2
  have hw₁_all : ∀ y : GraphLie ℚ D c, ⁅w₁, y⁆ = 0 := by
    let adW : GraphLie ℚ D c →ₗ[ℚ] GraphLie ℚ D c :=
      { toFun := fun y ↦ ⁅w₁, y⁆, map_add' := lie_add w₁, map_smul' := fun r y ↦ lie_smul r w₁ y }
    exact DFunLike.congr_fun ((GraphLie.basis ℚ D c).ext fun i ↦ by
      rcases i with v | k
      · simp only [GraphLie.basis_inl, LinearMap.zero_apply]
        change ⁅w₁, GraphLie.genVertex ℚ D c v⁆ = 0; fin_cases v
        · change ⁅w₁, GraphLie.genVertex ℚ D c 0⁆ = 0
          rw [add_lie, lie_self, zero_add,
            GraphLie.bracket_genVertex_genVertex_of_not_adj (by decide) (by decide)]
        · change ⁅w₁, GraphLie.genVertex ℚ D c 1⁆ = 0
          rw [add_lie, GraphLie.bracket_genVertex_genVertex_of_isOriented_adj hD (by decide),
            GraphLie.bracket_genVertex_genVertex_of_isOriented_rev hD (by decide), add_neg_cancel]
        · change ⁅w₁, GraphLie.genVertex ℚ D c 2⁆ = 0
          rw [add_lie, GraphLie.bracket_genVertex_genVertex_of_not_adj (by decide) (by decide),
            lie_self, add_zero]
        · change ⁅w₁, GraphLie.genVertex ℚ D c 3⁆ = 0
          rw [add_lie, GraphLie.bracket_genVertex_genVertex_of_isOriented_rev hD (by decide),
            GraphLie.bracket_genVertex_genVertex_of_isOriented_adj hD (by decide), neg_add_cancel]
      · simp [adW] : adW = 0)
  have hcenter_D' : ∀ z : GraphLie ℚ D' c', (∀ y : GraphLie ℚ D' c', ⁅z, y⁆ = 0) →
      z = z.labelPart () • GraphLie.genLabel ℚ D' c' () := by
    intro z hz
    have hcoeff : ∀ v : Fin 4, ∑ u : Fin 4, z.vertexPart u * edgeBracket ℚ D' c' u v () = 0 := by
      intro v; let l₀ : (Unit →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply ()
      have hv := congrArg (fun x : GraphLie ℚ D' c' ↦ l₀ x.labelPart)
        (hz (GraphLie.genVertex ℚ D' c' v))
      rw [GraphLie.lie_labelPart, GraphLie.zero_labelPart, map_zero,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum] at hv
      simpa [l₀] using hv
    have hD' : D'.IsOriented := hD.reverseArc 3 0
    have hval : ∀ u v : Fin 4, edgeBracket ℚ D' c' u v () =
        if D'.Adj u v then 1 else if D'.Adj v u then -1 else 0 := fun u v ↦ by
      by_cases huv : D'.Adj u v
      · simp [huv, edgeBracket_of_isOriented_adj hD' huv]
      · by_cases hvu : D'.Adj v u
        exacts [by simp [huv, hvu, edgeBracket_of_isOriented_rev hD' hvu],
          by simp [huv, hvu, edgeBracket_of_not_adj huv hvu]]
    have eq1 := hcoeff 1; have eq3 := hcoeff 3; have eq0 := hcoeff 0; have eq2 := hcoeff 2
    simp only [Fin.sum_univ_four, hval] at eq1 eq3 eq0 eq2
    have d01 : D'.Adj 0 1 := by decide
    have d12 : D'.Adj 1 2 := by decide
    have d23 : D'.Adj 2 3 := by decide
    have d03 : D'.Adj 0 3 := by decide
    have n02 : ¬ D'.Adj 0 2 := by decide
    have n20 : ¬ D'.Adj 2 0 := by decide
    have n13 : ¬ D'.Adj 1 3 := by decide
    have n31 : ¬ D'.Adj 3 1 := by decide
    simp only [d01, d12, d23, d03, hD'.isLoopless.not_adj_self, hD'.not_adj_symm d01,
      hD'.not_adj_symm d12, hD'.not_adj_symm d23, hD'.not_adj_symm d03, n02, n20, n13, n31,
      ↓reduceIte, mul_zero, mul_one, mul_neg] at eq1 eq3 eq0 eq2
    have hvp : z.vertexPart = 0 := by ext v; fin_cases v <;> dsimp only <;> simp <;> linarith
    have hlp : z.labelPart = Finsupp.single () (z.labelPart ()) := by ext; simp
    conv_lhs => rw [GraphLie.eq_vertex_add_label z, hvp, hlp]
    simp
  let z₀ : GraphLie ℚ D c := GraphLie.genLabel ℚ D c ()
  have hw₁_eq := hcenter_D' (e w₁) fun y ↦ by
    obtain ⟨y₀, rfl⟩ := e.surjective y
    have h : e ⁅w₁, y₀⁆ = 0 := by rw [hw₁_all y₀, map_zero]
    rwa [e.map_lie] at h
  have hz₀_eq := hcenter_D' (e z₀) fun y ↦ by
    obtain ⟨y₀, rfl⟩ := e.surjective y
    have h : e ⁅z₀, y₀⁆ = 0 := by rw [GraphLie.genLabel_bracket, map_zero]
    rwa [e.map_lie] at h
  let r₁ : ℚ := (e w₁).labelPart (); let r₂ : ℚ := (e z₀).labelPart ()
  have hr₂_ne : r₂ ≠ 0 := fun hr₂ ↦ by
    have hez0 : e z₀ = 0 := by rw [hz₀_eq]; simp [r₂, hr₂]
    exact GraphLie.genLabel_ne_zero () (e.injective (hez0.trans (map_zero e).symm))
  have hlin : e (r₂ • w₁ - r₁ • z₀) = 0 := by
    rw [map_sub, map_smul, map_smul, hw₁_eq, hz₀_eq, smul_smul, smul_smul, mul_comm r₂ r₁, sub_self]
  have hv0 := congrArg (fun x : GraphLie ℚ D c ↦ x.vertexPart 0)
    (e.injective (hlin.trans (map_zero e).symm))
  exact hr₂_ne (by simpa [w₁, z₀] using hv0)
end Witnesses
end PaperLib.LieAlgebra
