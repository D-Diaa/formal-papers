/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Components

/-!
# Digraph Attractors, Terminal Strong Components, and Isomorphism Invariance

This module develops the theory of out-closed vertex sets and attractors (minimal nonempty
out-closed sets) on directed graphs (`Digraph V`, permitting self-loops) over arbitrary and finite
vertex types, building on `PaperLib.Combinatorics.Digraph.Components`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Digraph.IsOutClosed`: a vertex subset `X : Set V` with no outgoing arcs of `D`.
* `Digraph.IsAttractor`: a minimal nonempty out-closed subset of `D`.
* `Digraph.attractors`: the family `{X : Set V | D.IsAttractor X}` of all attractors of `D`.
* `Digraph.attractorCount`: the cardinality `Nat.card {X : Set V // D.IsAttractor X}`.
* `Digraph.attractorEquivSinkSCC`: canonical bijection between attractors and sink strongly
  connected components of `D`.
* `Digraph.Iso.attractorEquiv`: canonical bijection on attractors induced by a digraph isomorphism.

## Main results

* `Digraph.IsOutClosed.mem_of_reflTransGen`, `Digraph.IsOutClosed.compl_no_adj`,
  `Digraph.isOutClosed_univ`, `Digraph.isOutClosed_empty`, `Digraph.isOutClosed_inter`,
  `Digraph.isOutClosed_union`, `Digraph.IsOutClosed.anti`: closure calculus for out-closed sets.
* `Digraph.IsAttractor.reflTransGen`, `Digraph.IsAttractor.isStronglyConnected_induce`,
  `Digraph.isAttractor_iff_exists_isSink_carrier`: unconditional equivalence between attractors
  and vertex carriers of sink strongly connected components on arbitrary vertex types.
* `Digraph.IsAttractor.disjoint_of_ne`, `Digraph.IsAttractor.eq_of_nonempty_inter`,
  `Digraph.IsAttractor.eq_singleton_iff_forall_not_adj`, `Digraph.isAttractor_singleton_iff`,
  `Digraph.isAttractor_singleton_iff_isSink`,
  `Digraph.isAttractor_univ_iff_nonempty_and_isStronglyConnected`,
  `Digraph.isAttractor_univ_iff_isStronglyConnected`: pairwise disjointness, singleton criteria
  (handling self-loops), and global attraction.
* `Digraph.attractorCount_eq_card_sinkSCC`, `Digraph.exists_reflTransGen_isAttractor_of_finite`,
  `Digraph.exists_isAttractor_of_finite`, `Digraph.one_le_attractorCount`,
  `Digraph.card_sinkVertices_le_attractorCount`,
  `Digraph.max_one_card_sinkVertices_le_attractorCount`,
  `Digraph.unique_isAttractor_iff_forall_reflTransGen`: counting, finite reachability and
  existence, sink-vertex lower bounds, and the unique-attractor reachability characterization.
* `Digraph.Iso.image_isOutClosed_iff`, `Digraph.Iso.image_isAttractor_iff`,
  `Digraph.Iso.attractorEquiv_refl`, `Digraph.Iso.attractorEquiv_trans`,
  `Digraph.Iso.attractorCount_eq`: functorial isomorphism invariance of attractors and counts.
* `Digraph.isAttractor_univ_cycleFinThree`, `Digraph.isAttractor_twoCycleWithTailFinThree`,
  `Digraph.isAttractor_singleton_selfLoop_finThree`: concrete `Fin 3` positive and sharpness
  witnesses.

## Implementation notes

On an empty vertex type `IsEmpty V`, `D.attractors = ∅` and `D.attractorCount = 0`, whereas
`D.IsStronglyConnected` holds vacuously; hence `Digraph.isAttractor_univ_iff_isStronglyConnected`
requires `[Nonempty V]`, while `Digraph.isAttractor_univ_iff_nonempty_and_isStronglyConnected`
holds unconditionally. Because `Digraph V` permits self-loops, `{v}` is an attractor iff
`∀ w ≠ v, ¬ D.Adj v w`, strictly weaker than `D.IsSink v` (`∀ w, ¬ D.Adj v w`); thus
`Digraph.card_sinkVertices_le_attractorCount` can be strict both on non-singleton attractors and
on self-looping vertices. On infinite vertex types, an infinite forward ray `n → n + 1` has no
attractors, and adjoining a disjoint sink vertex yields a unique attractor unreachable from the
ray, showing `[Finite V]` is necessary in `exists_isAttractor_of_finite` and
`unique_isAttractor_iff_forall_reflTransGen`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007, doi:10.1007/978-1-84628-970-5.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  doi:10.1007/978-3-662-53622-3.
* H. E. Robbins, *A Theorem on Graphs, with an Application to a Problem of Traffic Control*,
  The American Mathematical Monthly 46 (1939), 281–283, doi:10.2307/2303897.
* I. Gessel and D.-L. Wang, *Depth-first search as a combinatorial correspondence*, Journal of
  Combinatorial Theory, Series A 26 (1979), 308–313, doi:10.1016/0097-3165(79)90108-0.

## Tags

digraph, attractor, out-closed set, sink strong component, isomorphism invariance
-/

public section

open Function Relation

namespace Digraph

section OutClosedAndAttractor

variable {V : Type*}

/-- A subset `X : Set V` is out-closed in `D` if no directed arc of `D` leaves `X`. -/
@[expose] def IsOutClosed (D : Digraph V) (X : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, D.Adj u v → v ∈ X

/-- Definitional unfolding of `Digraph.IsOutClosed`. -/
lemma isOutClosed_def (D : Digraph V) (X : Set V) :
    D.IsOutClosed X = ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, D.Adj u v → v ∈ X := rfl

/-- Characterization of `Digraph.IsOutClosed`. -/
@[simp, grind =] theorem isOutClosed_iff {D : Digraph V} {X : Set V} :
    D.IsOutClosed X ↔ ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, D.Adj u v → v ∈ X := .rfl

/-- Any out-closed subset is closed under reflexive-transitive directed reachability. -/
theorem IsOutClosed.mem_of_reflTransGen {D : Digraph V} {X : Set V} (h : D.IsOutClosed X)
    {u v : V} (hu : u ∈ X) (huv : ReflTransGen D.Adj u v) : v ∈ X := by
  induction huv with
  | refl => exact hu
  | tail _ hxy ih => exact h ih hxy

/-- No arc of `D` runs from a vertex in an out-closed subset `X` to a vertex in its complement. -/
theorem IsOutClosed.compl_no_adj {D : Digraph V} {X : Set V} (h : D.IsOutClosed X) {u v : V}
    (hu : u ∈ X) (hv : v ∈ Xᶜ) : ¬ D.Adj u v :=
  fun huv ↦ hv (h hu huv)

/-- The universal vertex set `Set.univ` is out-closed in every digraph. -/
theorem isOutClosed_univ (D : Digraph V) : D.IsOutClosed Set.univ :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- The empty vertex set `∅` is out-closed in every digraph. -/
theorem isOutClosed_empty (D : Digraph V) : D.IsOutClosed ∅ :=
  fun _ hu ↦ hu.elim

/-- The intersection of two out-closed subsets is out-closed. -/
theorem isOutClosed_inter {D : Digraph V} {X Y : Set V} (hX : D.IsOutClosed X)
    (hY : D.IsOutClosed Y) : D.IsOutClosed (X ∩ Y) :=
  fun _ hu _ huv ↦ ⟨hX hu.1 huv, hY hu.2 huv⟩

/-- The union of two out-closed subsets is out-closed. -/
theorem isOutClosed_union {D : Digraph V} {X Y : Set V} (hX : D.IsOutClosed X)
    (hY : D.IsOutClosed Y) : D.IsOutClosed (X ∪ Y) :=
  fun _ hu _ huv ↦ hu.elim (fun h ↦ .inl (hX h huv)) fun h ↦ .inr (hY h huv)

/-- Out-closedness is downward closed under spanning subdigraph inclusion. -/
theorem IsOutClosed.anti {D₁ D₂ : Digraph V} {X : Set V} (hle : D₁ ≤ D₂)
    (h : D₂.IsOutClosed X) : D₁.IsOutClosed X :=
  fun _ hu _ huv ↦ h hu (hle huv)

/-- A subset `X : Set V` is an attractor of `D` if it is nonempty, out-closed in `D`, and minimal
among nonempty out-closed subsets of `D`. -/
@[expose] def IsAttractor (D : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ D.IsOutClosed X ∧ ∀ Y : Set V, Y.Nonempty → D.IsOutClosed Y → Y ⊆ X → Y = X

/-- Definitional unfolding of `Digraph.IsAttractor`. -/
lemma isAttractor_def (D : Digraph V) (X : Set V) :
    D.IsAttractor X =
      (X.Nonempty ∧ D.IsOutClosed X ∧ ∀ Y : Set V, Y.Nonempty → D.IsOutClosed Y → Y ⊆ X → Y = X) :=
  rfl

/-- Characterization of `Digraph.IsAttractor`. -/
@[simp, grind =] theorem isAttractor_iff {D : Digraph V} {X : Set V} :
    D.IsAttractor X ↔
      X.Nonempty ∧ D.IsOutClosed X ∧ ∀ Y : Set V, Y.Nonempty → D.IsOutClosed Y → Y ⊆ X → Y = X :=
  .rfl

/-- Every attractor is nonempty. -/
theorem IsAttractor.nonempty {D : Digraph V} {X : Set V} (h : D.IsAttractor X) : X.Nonempty := h.1

/-- Every attractor is out-closed. -/
theorem IsAttractor.isOutClosed {D : Digraph V} {X : Set V} (h : D.IsAttractor X) :
    D.IsOutClosed X :=
  h.2.1

/-- Any nonempty out-closed subset contained in an attractor `X` equals `X`. -/
theorem IsAttractor.eq_of_subset {D : Digraph V} {X Y : Set V} (hX : D.IsAttractor X)
    (hYne : Y.Nonempty) (hYclosed : D.IsOutClosed Y) (hYX : Y ⊆ X) : Y = X :=
  hX.2.2 Y hYne hYclosed hYX

end OutClosedAndAttractor

section SinkSCCEquivalence

variable {V : Type*}

/-- Every pair of vertices in an attractor is connected by a directed walk in `D`. -/
theorem IsAttractor.reflTransGen {D : Digraph V} {X : Set V} (hX : D.IsAttractor X) {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) : ReflTransGen D.Adj u v := by
  let Y : Set V := {w : V | ReflTransGen D.Adj u w}
  have hYne : Y.Nonempty := ⟨u, .refl⟩
  have hYclosed : D.IsOutClosed Y := fun _ hax _ hxy ↦ hax.tail hxy
  have hYX : Y ⊆ X := fun _ hw ↦ hX.isOutClosed.mem_of_reflTransGen hu hw
  exact (hX.eq_of_subset hYne hYclosed hYX ▸ hv : v ∈ Y)

/-- **Attractor–sink-SCC equivalence**: on an arbitrary vertex type `V`, a subset `X : Set V` is
an attractor of `D` if and only if `X` is the vertex carrier of a sink strongly connected
component of `D`. -/
theorem isAttractor_iff_exists_isSink_carrier {D : Digraph V} {X : Set V} :
    D.IsAttractor X ↔ ∃ C : D.SCC, C.IsSink ∧ C.carrier = X := by
  constructor
  · intro hX
    obtain ⟨v, hv⟩ := hX.nonempty
    obtain ⟨hcar, hsink⟩ :=
      isSink_of_closed_adj (fun _ hu _ hw ↦ hX.reflTransGen hu hw) hX.isOutClosed hv
    exact ⟨D.toSCC v, hsink, hcar⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨C.carrier_nonempty, SCC.isSink_iff_forall_adj.mp hC, fun Y hYne hYclosed hYC ↦ ?_⟩
    obtain ⟨y, hy⟩ := hYne
    refine Set.Subset.antisymm hYC fun x hx ↦ ?_
    exact hYclosed.mem_of_reflTransGen hy (SCC.reflTransGen_of_mem_carrier (hYC hy) hx)

/-- The subdigraph induced on any attractor is strongly connected. -/
theorem IsAttractor.isStronglyConnected_induce {D : Digraph V} {X : Set V} (hX : D.IsAttractor X) :
    (D.induce X).IsStronglyConnected := by
  obtain ⟨C, -, rfl⟩ := isAttractor_iff_exists_isSink_carrier.mp hX
  exact isStronglyConnected_induce_scc C

/-- Two attractors whose intersection is nonempty must coincide. -/
theorem IsAttractor.eq_of_nonempty_inter {D : Digraph V} {X Y : Set V} (hX : D.IsAttractor X)
    (hY : D.IsAttractor Y) (hne : (X ∩ Y).Nonempty) : X = Y :=
  let hclosed := isOutClosed_inter hX.isOutClosed hY.isOutClosed
  (hX.eq_of_subset hne hclosed Set.inter_subset_left).symm.trans
    (hY.eq_of_subset hne hclosed Set.inter_subset_right)

/-- Distinct attractors of `D` are pairwise disjoint. -/
theorem IsAttractor.disjoint_of_ne {D : Digraph V} {X Y : Set V} (hX : D.IsAttractor X)
    (hY : D.IsAttractor Y) (hne : X ≠ Y) : Disjoint X Y :=
  Set.disjoint_iff_inter_eq_empty.mpr <|
    Set.not_nonempty_iff_eq_empty.mp fun hinter ↦ hne (hX.eq_of_nonempty_inter hY hinter)

/-- Given a vertex `v` in an attractor `X`, `X = {v}` if and only if no directed arc leaves `v` to
any vertex `w ≠ v`. -/
theorem IsAttractor.eq_singleton_iff_forall_not_adj {D : Digraph V} {X : Set V}
    (hX : D.IsAttractor X) {v : V} (hv : v ∈ X) :
    X = {v} ↔ ∀ w ≠ v, ¬ D.Adj v w := by
  constructor
  · rintro rfl w hne hadj
    exact hne (hX.isOutClosed hv hadj)
  · intro hno
    have hclosed : D.IsOutClosed {v} := fun u hu w huw ↦ by
      obtain rfl := hu
      by_contra hw
      exact hno w hw huw
    exact (hX.eq_of_subset (Set.singleton_nonempty v) hclosed
      (Set.singleton_subset_iff.mpr hv)).symm

/-- A singleton `{v}` is an attractor of `D` if and only if no directed arc leaves `v` to any
distinct vertex `w ≠ v` (self-loops at `v` are permitted). -/
theorem isAttractor_singleton_iff {D : Digraph V} {v : V} :
    D.IsAttractor {v} ↔ ∀ w ≠ v, ¬ D.Adj v w := by
  constructor
  · intro h
    exact (h.eq_singleton_iff_forall_not_adj rfl).mp rfl
  · intro h
    refine ⟨Set.singleton_nonempty v, fun u hu w huw ↦ ?_, fun Y hYne _ hYsub ↦ ?_⟩
    · obtain rfl := hu
      by_contra hw
      exact h w hw huw
    · obtain ⟨y, hy⟩ := hYne
      obtain rfl := hYsub hy
      exact Set.Subset.antisymm hYsub (Set.singleton_subset_iff.mpr hy)

/-- Every sink vertex forms a singleton attractor. -/
theorem isAttractor_singleton_of_isSink {D : Digraph V} {v : V} (hv : D.IsSink v) :
    D.IsAttractor {v} :=
  isAttractor_singleton_iff.mpr fun w _ ↦ hv w

/-- In a loopless digraph, `{v}` is an attractor if and only if `v` is a sink. -/
theorem isAttractor_singleton_iff_isSink {D : Digraph V} (hD : D.IsLoopless) {v : V} :
    D.IsAttractor {v} ↔ D.IsSink v := by
  rw [isAttractor_singleton_iff, isSink_iff]
  refine ⟨fun h w hadj ↦ h w (hD.ne_of_adj hadj).symm hadj, fun h w _ ↦ h w⟩

/-- On an arbitrary vertex type `V`, `Set.univ` is an attractor of `D` if and only if `V` is
nonempty and `D` is strongly connected. -/
theorem isAttractor_univ_iff_nonempty_and_isStronglyConnected (D : Digraph V) :
    D.IsAttractor Set.univ ↔ Nonempty V ∧ D.IsStronglyConnected := by
  constructor
  · intro h
    exact ⟨⟨h.nonempty.some⟩, fun u v ↦ h.reflTransGen (Set.mem_univ u) (Set.mem_univ v)⟩
  · rintro ⟨_, hsc⟩
    refine ⟨Set.univ_nonempty, isOutClosed_univ D, fun Y hYne hYclosed _ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hYne
    exact Set.eq_univ_of_forall fun v ↦ hYclosed.mem_of_reflTransGen hu (hsc u v)

/-- On a nonempty vertex type `V`, `Set.univ` is an attractor of `D` if and only if `D` is
strongly connected. -/
theorem isAttractor_univ_iff_isStronglyConnected [Nonempty V] (D : Digraph V) :
    D.IsAttractor Set.univ ↔ D.IsStronglyConnected :=
  (isAttractor_univ_iff_nonempty_and_isStronglyConnected D).trans
    (and_iff_right ‹Nonempty V›)

end SinkSCCEquivalence

section CountingAndFiniteExistence

variable {V : Type*}

/-- The set of all attractors of `D`. -/
@[expose] def attractors (D : Digraph V) : Set (Set V) := {X | D.IsAttractor X}

/-- Definitional unfolding of `Digraph.attractors`. -/
lemma attractors_def (D : Digraph V) : D.attractors = {X | D.IsAttractor X} := rfl

/-- Membership characterization for `Digraph.attractors`. -/
@[simp, grind =] theorem mem_attractors_iff {D : Digraph V} {X : Set V} :
    X ∈ D.attractors ↔ D.IsAttractor X := .rfl

/-- Distinct attractors in `D.attractors` are pairwise disjoint. -/
theorem pairwiseDisjoint_attractors (D : Digraph V) : D.attractors.PairwiseDisjoint id :=
  fun _ hX _ hY hne ↦ hX.disjoint_of_ne hY hne

/-- Every digraph on an empty vertex type has no attractors. -/
@[simp] theorem attractors_of_isEmpty [IsEmpty V] (D : Digraph V) : D.attractors = ∅ := by
  ext X
  simp only [mem_attractors_iff, Set.mem_empty_iff_false, iff_false]
  intro hX
  obtain ⟨v, _⟩ := hX.nonempty
  exact isEmptyElim v

/-- The number of attractors of `D`, defined as `Nat.card {X : Set V // D.IsAttractor X}`. -/
@[expose] noncomputable def attractorCount (D : Digraph V) : ℕ :=
  Nat.card {X : Set V // D.IsAttractor X}

/-- Definitional unfolding of `Digraph.attractorCount`. -/
lemma attractorCount_def (D : Digraph V) :
    D.attractorCount = Nat.card {X : Set V // D.IsAttractor X} := rfl

/-- `D.attractorCount` coincides with `D.attractors.ncard`. -/
theorem attractorCount_eq_ncard (D : Digraph V) : D.attractorCount = D.attractors.ncard := rfl

/-- Every digraph on an empty vertex type has `attractorCount = 0`. -/
@[simp, grind =] theorem attractorCount_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.attractorCount = 0 := by
  have : IsEmpty {X : Set V // D.IsAttractor X} :=
    ⟨fun ⟨_, hX⟩ ↦ let ⟨v, _⟩ := hX.nonempty; isEmptyElim v⟩
  rw [attractorCount_def, Nat.card_of_isEmpty]

/-- Every strongly connected digraph on a nonempty vertex type has a unique attractor (`Set.univ`),
and hence `attractorCount = 1`. -/
theorem attractorCount_eq_one_of_isStronglyConnected [Nonempty V] {D : Digraph V}
    (h : D.IsStronglyConnected) : D.attractorCount = 1 := by
  have huniv : D.IsAttractor Set.univ := (isAttractor_univ_iff_isStronglyConnected D).mpr h
  have : Unique {X : Set V // D.IsAttractor X} :=
    { default := ⟨Set.univ, huniv⟩
      uniq := fun ⟨X, hX⟩ ↦ Subtype.ext <|
        hX.eq_of_nonempty_inter huniv (by simpa using hX.nonempty) }
  rw [attractorCount_def, Nat.card_unique]

/-- On a nonempty vertex type, the complete digraph `⊤` has `attractorCount = 1`. -/
@[simp] theorem attractorCount_top [Nonempty V] : (⊤ : Digraph V).attractorCount = 1 :=
  attractorCount_eq_one_of_isStronglyConnected isStronglyConnected_top

/-- In the empty digraph `⊥`, the attractors are precisely the singletons, so `attractorCount`
equals `Nat.card V`. -/
@[simp] theorem attractorCount_bot : (⊥ : Digraph V).attractorCount = Nat.card V := by
  let e : V ≃ {X : Set V // (⊥ : Digraph V).IsAttractor X} :=
    { toFun := fun v ↦ ⟨{v}, isAttractor_singleton_of_isSink (isSink_bot v)⟩
      invFun := fun X ↦ X.2.nonempty.some
      left_inv := fun v ↦ Set.mem_singleton_iff.mp (Set.singleton_nonempty v).some_mem
      right_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| by
        have hv : hX.nonempty.some ∈ X := hX.nonempty.some_mem
        exact ((hX.eq_singleton_iff_forall_not_adj hv).mpr fun _ _ h ↦ h).symm }
  rw [attractorCount_def]
  exact Nat.card_congr e.symm

/-- Canonical bijection between the attractors of `D` and the sink strongly connected components
of `D`. -/
@[expose] noncomputable def attractorEquivSinkSCC (D : Digraph V) :
    {X : Set V // D.IsAttractor X} ≃ {C : D.SCC // C.IsSink} where
  toFun X :=
    let h := isAttractor_iff_exists_isSink_carrier.mp X.2
    ⟨h.choose, h.choose_spec.1⟩
  invFun C := ⟨C.1.carrier, isAttractor_iff_exists_isSink_carrier.mpr ⟨C.1, C.2, rfl⟩⟩
  left_inv X := Subtype.ext (isAttractor_iff_exists_isSink_carrier.mp X.2).choose_spec.2
  right_inv C := by
    apply Subtype.ext
    apply SCC.carrier_injective D
    exact (isAttractor_iff_exists_isSink_carrier.mp
      (isAttractor_iff_exists_isSink_carrier.mpr ⟨C.1, C.2, rfl⟩)).choose_spec.2

/-- The carrier of `D.attractorEquivSinkSCC X` equals `X.1`. -/
@[simp] theorem carrier_attractorEquivSinkSCC (D : Digraph V)
    (X : {X : Set V // D.IsAttractor X}) :
    (D.attractorEquivSinkSCC X).1.carrier = X.1 :=
  (isAttractor_iff_exists_isSink_carrier.mp X.2).choose_spec.2

/-- The inverse of `D.attractorEquivSinkSCC` sends `C` to `C.1.carrier`. -/
@[simp] theorem coe_attractorEquivSinkSCC_symm (D : Digraph V)
    (C : {C : D.SCC // C.IsSink}) :
    (D.attractorEquivSinkSCC.symm C).1 = C.1.carrier := rfl

/-- For any vertex `v ∈ X.1`, `D.attractorEquivSinkSCC X` is the component `D.toSCC v`. -/
theorem attractorEquivSinkSCC_apply_eq_toSCC {D : Digraph V}
    (X : {X : Set V // D.IsAttractor X}) {v : V} (hv : v ∈ X.1) :
    (D.attractorEquivSinkSCC X).1 = D.toSCC v := by
  have hv' : v ∈ (D.attractorEquivSinkSCC X).1.carrier := by
    rw [carrier_attractorEquivSinkSCC]
    exact hv
  exact (SCC.mem_carrier.mp hv').symm

/-- The number of attractors of `D` equals the number of sink strongly connected components of
`D`. -/
theorem attractorCount_eq_card_sinkSCC (D : Digraph V) :
    D.attractorCount = Nat.card {C : D.SCC // C.IsSink} :=
  Nat.card_congr D.attractorEquivSinkSCC

/-- On a finite vertex type, every vertex reaches at least one attractor along
`Relation.ReflTransGen D.Adj`. -/
theorem exists_reflTransGen_isAttractor_of_finite [Finite V] (D : Digraph V) (v : V) :
    ∃ X, D.IsAttractor X ∧ ∃ w ∈ X, ReflTransGen D.Adj v w := by
  obtain ⟨S, hS, hle⟩ := D.exists_isSink_le (D.toSCC v)
  obtain ⟨w, hw⟩ := S.carrier_nonempty
  refine ⟨S.carrier, isAttractor_iff_exists_isSink_carrier.mpr ⟨S, hS, rfl⟩, w, hw, ?_⟩
  exact toSCC_le_iff.mp (hw.symm ▸ hle)

/-- Every digraph on a finite nonempty vertex type possesses at least one attractor. -/
theorem exists_isAttractor_of_finite [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ X, D.IsAttractor X :=
  let ⟨v⟩ := ‹Nonempty V›
  let ⟨X, hX, _⟩ := D.exists_reflTransGen_isAttractor_of_finite v
  ⟨X, hX⟩

/-- Every digraph on a finite nonempty vertex type has at least one attractor
(`1 ≤ D.attractorCount`). -/
theorem one_le_attractorCount [Finite V] [Nonempty V] (D : Digraph V) : 1 ≤ D.attractorCount := by
  have : Finite {X : Set V // D.IsAttractor X} := Finite.of_equiv _ D.attractorEquivSinkSCC.symm
  obtain ⟨X, hX⟩ := D.exists_isAttractor_of_finite
  have : Nonempty {X : Set V // D.IsAttractor X} := ⟨⟨X, hX⟩⟩
  rw [attractorCount_def]
  exact Nat.card_pos

/-- On a finite vertex type, the number of sink vertices (vertices with no outgoing arcs) is at
most `D.attractorCount`. -/
theorem card_sinkVertices_le_attractorCount [Finite V] (D : Digraph V) :
    Nat.card {v : V // ∀ w, ¬ D.Adj v w} ≤ D.attractorCount := by
  have : Finite {X : Set V // D.IsAttractor X} := Finite.of_equiv _ D.attractorEquivSinkSCC.symm
  let f : {v : V // ∀ w, ¬ D.Adj v w} → {X : Set V // D.IsAttractor X} :=
    fun v ↦ ⟨{v.1}, isAttractor_singleton_of_isSink v.2⟩
  have hfinj : Injective f := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val heq))
  rw [attractorCount_def]
  exact Nat.card_le_card_of_injective f hfinj

/-- On a finite nonempty vertex type, `D.attractorCount` is at least the maximum of `1` and the
number of sink vertices. -/
theorem max_one_card_sinkVertices_le_attractorCount [Finite V] [Nonempty V] (D : Digraph V) :
    max 1 (Nat.card {v : V // ∀ w, ¬ D.Adj v w}) ≤ D.attractorCount :=
  max_le (one_le_attractorCount D) (card_sinkVertices_le_attractorCount D)

/-- **Unique-attractor reachability characterization**: in a finite digraph `D` with an attractor
`X`, `X` is the unique attractor of `D` if and only if every vertex `v : V` reaches some vertex
`w ∈ X` along `Relation.ReflTransGen D.Adj`. -/
theorem unique_isAttractor_iff_forall_reflTransGen [Finite V] {D : Digraph V}
    {X : Set V} (hX : D.IsAttractor X) :
    (∀ Y, D.IsAttractor Y → Y = X) ↔ ∀ v : V, ∃ w ∈ X, ReflTransGen D.Adj v w := by
  constructor
  · intro huniq v
    obtain ⟨Y, hY, w, hw, hvw⟩ := D.exists_reflTransGen_isAttractor_of_finite v
    exact ⟨w, huniq Y hY ▸ hw, hvw⟩
  · intro hreach Y hY
    obtain ⟨v, hv⟩ := hY.nonempty
    obtain ⟨w, hwX, hvw⟩ := hreach v
    have hwY : w ∈ Y := hY.isOutClosed.mem_of_reflTransGen hv hvw
    exact hY.eq_of_nonempty_inter hX ⟨w, hwY, hwX⟩

end CountingAndFiniteExistence

section IsoInvariance

variable {V W : Type*}

/-- Digraph isomorphisms preserve and reflect out-closed subsets under image. -/
theorem Iso.image_isOutClosed_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {X : Set V} :
    E.IsOutClosed (φ '' X) ↔ D.IsOutClosed X := by
  constructor
  · intro hE u hu v huv
    obtain ⟨v', hv', heq⟩ := hE ⟨u, hu, rfl⟩ (φ.map_rel_iff.mpr huv)
    exact φ.injective heq ▸ hv'
  · rintro hD _ ⟨u, hu, rfl⟩ y huy
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact ⟨v, hD hu (φ.map_rel_iff.mp huy), rfl⟩

/-- Digraph isomorphisms preserve and reflect attractors under image. -/
theorem Iso.image_isAttractor_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {X : Set V} :
    E.IsAttractor (φ '' X) ↔ D.IsAttractor X := by
  constructor
  · intro hE
    refine ⟨Set.image_nonempty.mp hE.nonempty, φ.image_isOutClosed_iff.mp hE.isOutClosed,
      fun Y hYne hYclosed hYX ↦ ?_⟩
    have hEq := hE.eq_of_subset (hYne.image φ) (φ.image_isOutClosed_iff.mpr hYclosed)
      (Set.image_mono hYX)
    exact (Set.image_injective.mpr φ.injective) hEq
  · intro hD
    refine ⟨hD.nonempty.image φ, φ.image_isOutClosed_iff.mpr hD.isOutClosed,
      fun Z hZne hZclosed hZX ↦ ?_⟩
    have hZimg : φ '' (φ.symm '' Z) = Z := φ.toEquiv.image_symm_image Z
    have hYsub : φ.symm '' Z ⊆ X := by
      rintro u ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hxw⟩ := hZX hw
      have hxu : x = φ.symm w := φ.injective (hxw.trans (φ.apply_symm_apply w).symm)
      exact hxu ▸ hx
    have hEq : φ.symm '' Z = X :=
      hD.eq_of_subset (hZne.image φ.symm)
        ((Iso.image_isOutClosed_iff (D := E) (E := D) φ.symm).mpr hZclosed) hYsub
    rw [← hZimg, hEq]

/-- A digraph isomorphism `φ : D.Iso E` induces a canonical bijection between the attractors of
`D` and the attractors of `E`, sending `X` to `φ '' X`. -/
@[expose] def Iso.attractorEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    {X : Set V // D.IsAttractor X} ≃ {Y : Set W // E.IsAttractor Y} where
  toFun X := ⟨φ '' X.1, φ.image_isAttractor_iff.mpr X.2⟩
  invFun Y :=
    ⟨φ.symm '' Y.1, (Iso.image_isAttractor_iff (D := E) (E := D) φ.symm).mpr Y.2⟩
  left_inv X := Subtype.ext (φ.toEquiv.symm_image_image X.1)
  right_inv Y := Subtype.ext (φ.toEquiv.image_symm_image Y.1)

/-- Forward evaluation of `φ.attractorEquiv` maps `X` to `φ '' X`. -/
@[simp] theorem Iso.attractorEquiv_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (X : {X : Set V // D.IsAttractor X}) :
    (φ.attractorEquiv X).1 = φ '' X.1 := rfl

/-- Inverse evaluation of `φ.attractorEquiv` maps `Y` to `φ.symm '' Y`. -/
@[simp] theorem Iso.attractorEquiv_symm_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (Y : {Y : Set W // E.IsAttractor Y}) :
    (φ.attractorEquiv.symm Y).1 = φ.symm '' Y.1 := rfl

/-- The attractor equivalence induced by the identity isomorphism is the identity equivalence. -/
@[simp] theorem Iso.attractorEquiv_refl (D : Digraph V) :
    Iso.attractorEquiv (D := D) (E := D) (RelIso.refl D.Adj) = Equiv.refl _ := by
  ext ⟨X, hX⟩ v
  simp

/-- The attractor equivalence is functorial under composition of digraph isomorphisms. -/
theorem Iso.attractorEquiv_trans {U : Type*} {D : Digraph V} {E : Digraph W} {F : Digraph U}
    (φ : D.Iso E) (ψ : E.Iso F) :
    Iso.attractorEquiv (D := D) (E := F) (φ.trans ψ) =
      φ.attractorEquiv.trans ψ.attractorEquiv := by
  ext ⟨X, hX⟩ u
  simp [Set.mem_image]

/-- Digraph isomorphisms preserve `attractorCount`. -/
theorem Iso.attractorCount_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.attractorCount = D.attractorCount :=
  (Nat.card_congr φ.attractorEquiv).symm

end IsoInvariance

section Witnesses

/-- In `cycleFinThree`, the whole vertex set `Set.univ` is an attractor. -/
theorem isAttractor_univ_cycleFinThree : cycleFinThree.IsAttractor Set.univ :=
  (isAttractor_univ_iff_isStronglyConnected cycleFinThree).mpr isStronglyConnected_cycleFinThree

/-- In `cycleFinThree`, the singleton `{0}` is not out-closed (because `0 → 1`). -/
theorem not_isOutClosed_singleton_cycleFinThree : ¬ cycleFinThree.IsOutClosed {0} := by
  intro h
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h rfl (by simp : cycleFinThree.Adj 0 1)
  simp at h1

/-- In `cycleFinThree`, the pair `{0, 1}` is not out-closed (because `1 → 2`). -/
theorem not_isOutClosed_pair_cycleFinThree : ¬ cycleFinThree.IsOutClosed {0, 1} := by
  intro h
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
    h (by simp) (by simp : cycleFinThree.Adj 1 2)
  simp at h2

/-- `cycleFinThree` has `attractorCount = 1`, strictly exceeding its `0` sink vertices. -/
theorem attractorCount_cycleFinThree : cycleFinThree.attractorCount = 1 :=
  attractorCount_eq_one_of_isStronglyConnected isStronglyConnected_cycleFinThree

/-- In `twoCycleWithTailFinThree`, the bidirected pair `{0, 1}` is an attractor. -/
theorem isAttractor_twoCycleWithTailFinThree : twoCycleWithTailFinThree.IsAttractor {0, 1} := by
  refine ⟨⟨0, .inl rfl⟩, fun u hu v huv ↦ ?_, fun Y hYne hYclosed hYsub ↦ ?_⟩
  · rcases hu with rfl | rfl <;> simp only [twoCycleWithTailFinThree_adj] at huv
    · rcases huv with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [.inr rfl, absurd h (by decide), absurd h (by decide)]
    · rcases huv with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
      exacts [absurd h (by decide), .inl rfl, absurd h (by decide)]
  · obtain ⟨y, hy⟩ := hYne
    have hy01 := hYsub hy
    refine Set.Subset.antisymm hYsub fun z hz ↦ ?_
    rcases hy01 with rfl | rfl
    · have h1 : (1 : Fin 3) ∈ Y := hYclosed hy (by simp)
      rcases hz with rfl | rfl <;> assumption
    · have h0 : (0 : Fin 3) ∈ Y := hYclosed hy (by simp)
      rcases hz with rfl | rfl <;> assumption

/-- In `twoCycleWithTailFinThree`, `Set.univ` is out-closed yet fails to be an attractor
(minimality fails because `{0, 1} ⊂ Set.univ` is a proper nonempty out-closed subset). -/
theorem not_isAttractor_univ_twoCycleWithTailFinThree :
    twoCycleWithTailFinThree.IsOutClosed Set.univ ∧
      ¬ twoCycleWithTailFinThree.IsAttractor Set.univ := by
  refine ⟨isOutClosed_univ twoCycleWithTailFinThree, fun huniv ↦ ?_⟩
  have heq : ({0, 1} : Set (Fin 3)) = Set.univ :=
    huniv.eq_of_subset ⟨0, .inl rfl⟩ isAttractor_twoCycleWithTailFinThree.isOutClosed
      (Set.subset_univ _)
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := heq.symm ▸ Set.mem_univ 2
  simp at h2

/-- In `twoCycleWithTailFinThree`, `{0}` is not out-closed (because `0 → 1`) and `{2}` is not
out-closed (because `2 → 0`). -/
theorem not_isOutClosed_singletons_twoCycleWithTailFinThree :
    ¬ twoCycleWithTailFinThree.IsOutClosed {0} ∧ ¬ twoCycleWithTailFinThree.IsOutClosed {2} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
      h rfl (by simp : twoCycleWithTailFinThree.Adj 0 1)
    simp at h1
  · have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) :=
      h rfl (by simp : twoCycleWithTailFinThree.Adj 2 0)
    simp at h0

/-- In `twoCycleWithTailFinThree`, `{0, 1}` is the unique attractor and `attractorCount = 1`. -/
theorem attractorCount_twoCycleWithTailFinThree : twoCycleWithTailFinThree.attractorCount = 1 := by
  have hreach : ∀ v : Fin 3, ∃ w ∈ ({0, 1} : Set (Fin 3)),
      ReflTransGen twoCycleWithTailFinThree.Adj v w := fun v ↦ by
    fin_cases v
    · exact ⟨0, .inl rfl, .refl⟩
    · exact ⟨1, .inr rfl, .refl⟩
    · exact ⟨0, .inl rfl, .single (by simp)⟩
  have huniq : ∀ Y, twoCycleWithTailFinThree.IsAttractor Y → Y = {0, 1} :=
    (unique_isAttractor_iff_forall_reflTransGen isAttractor_twoCycleWithTailFinThree).mpr hreach
  have : Unique {X : Set (Fin 3) // twoCycleWithTailFinThree.IsAttractor X} :=
    { default := ⟨{0, 1}, isAttractor_twoCycleWithTailFinThree⟩
      uniq := fun ⟨Y, hY⟩ ↦ Subtype.ext (huniq Y hY) }
  rw [attractorCount_def, Nat.card_unique]

/-- Positive self-loop witness on `Fin 3`: in `ofArcSet {(0, 0)}`, `{0}` is a singleton attractor
despite having the self-loop `(0, 0)`, illustrating why `w ≠ v` is sharp in
`isAttractor_singleton_iff`. -/
theorem isAttractor_singleton_selfLoop_finThree :
    let D : Digraph (Fin 3) := ofArcSet {(0, 0)}
    D.IsAttractor {0} ∧ ¬ D.IsSink 0 := by
  refine ⟨isAttractor_singleton_iff.mpr fun w hne hadj ↦ ?_, fun hsink ↦ hsink 0 (by simp)⟩
  simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hadj
  exact hne hadj.2

end Witnesses

end Digraph
