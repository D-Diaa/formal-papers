/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.TreeShift

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Top-Down Tree Automata, Edge Automata, Higher-Block Tree-Shifts, and Tree-SFT Reduction

This module develops the foundational theory of top-down tree automata over `FreeMonoid ι`,
edge tree automata, trimming of dead states, higher-block presentations of tree-shifts, and the
topological conjugacy reducing any tree-shift of finite type over a finite alphabet to the
accepted tree-shift of a trim edge tree automaton. All public declarations live in
`namespace PaperLib.SymbolicDynamics.FullShift` and are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton`: top-down tree automaton over
  branching alphabet `ι`, state space `Q`, and label alphabet `A` given by a local transition
  set `transitions : Set (Q × A × (ι → Q))` and transition predicate
  `trans : Q → A → (ι → Q) → Prop`.
* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.IsComputationTree` and
  `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.Accepts`: valid state-labeled
  computation trees and accepted labeled trees `FreeMonoid ι → A`.
* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.IsTrim` and
  `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.CanExtend`: deadlock-freeness and
  state extendability to full computation trees.
* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.IsEdgeAutomaton`: edge tree automata
  whose labels uniquely determine parent and child states.
* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.acceptedTreeShift`: the tree-shift
  `MulSubshift A (FreeMonoid ι)` accepted by a finite-state top-down tree automaton.
* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.trim`: trimming to extendable states.
* `PaperLib.SymbolicDynamics.FullShift.higherBlockTreeMap`,
  `PaperLib.SymbolicDynamics.FullShift.higherBlockTreeProj`,
  `PaperLib.SymbolicDynamics.FullShift.higherBlockTreeShift`, and
  `PaperLib.SymbolicDynamics.FullShift.higherBlockTreeEquiv`: height-`n` higher-block tree-shift
  presentations and their canonical topological conjugacies `MulSubshiftEquiv`.
* `PaperLib.SymbolicDynamics.FullShift.goldenMeanTreeAutomaton`,
  `PaperLib.SymbolicDynamics.FullShift.GoldenMeanEdgeLabel`, and
  `PaperLib.SymbolicDynamics.FullShift.goldenMeanEdgeAutomaton`: concrete golden-mean tree
  automata and edge labels over `Bool`.

## Main results

* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.IsEdgeAutomaton.unique_computationTree`:
  uniqueness of computation trees for edge tree automata.
* `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.isTrim_iff_forall_canExtend`,
  `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.isTrim_trim`,
  `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.IsEdgeAutomaton.trim`, and
  `PaperLib.SymbolicDynamics.FullShift.TopDownTreeAutomaton.acceptedTreeShift_trim`:
  characterization of trimness and invariance of the accepted tree-shift and edge property under
  trimming.
* `MulSubshift.IsOfFiniteType.exists_edgeTreeAutomaton_conjugacy` (in
  `PaperLib.SymbolicDynamics.FullShift`):
  conjugacy of any tree-shift of finite type over a finite alphabet to the accepted tree-shift of
  a trim edge tree automaton.
* `PaperLib.SymbolicDynamics.FullShift.acceptedTreeShift_goldenMeanTreeAutomaton` and
  `PaperLib.SymbolicDynamics.FullShift.exists_trim_isEdgeAutomaton_nonempty`: identification of the
  golden-mean tree-shift and nontriviality of trim edge tree automata.

## References

* N. Aubrun and M.-P. Béal, *Tree-shifts of finite type*, Theor. Comput. Sci. **459** (2012),
  16–25, `doi:10.1016/j.tcs.2012.07.020`.
* N. Aubrun and M.-P. Béal, *Sofic and Almost of Finite Type Tree-Shifts*, in *Developments in
  Language Theory (DLT 2010)*, Lecture Notes in Computer Science, Springer, 2010, pp. 12–24,
  `doi:10.1007/978-3-642-13182-0_2`.
* J.-C. Ban and C.-H. Chang, *Tree-shifts: Irreducibility, mixing, and the chaos of tree-shifts*,
  Trans. Amer. Math. Soc. **369** (2017), no. 12, 8389–8407, `doi:10.1090/tran/6906`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, `doi:10.1017/9781108899727`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer, 2010,
  `doi:10.1007/978-3-642-14034-1`.

## Tags

symbolic dynamics, tree-shift, tree automaton, edge automaton, higher-block shift, finite type
-/

public section

noncomputable section

open Set
open _root_.SymbolicDynamics.FullShift

namespace PaperLib.SymbolicDynamics.FullShift

/-! ### Top-down tree automata, computation trees, trimness, and edge automata -/

section TreeAutomatonDefs

/-- A **top-down tree automaton** over branching alphabet `ι`, state space `Q`, and label
alphabet `A`, given by a local transition set `transitions : Set (Q × A × (ι → Q))` linking a
parent state `q : Q`, a vertex label `a : A`, and a tuple `c : ι → Q` of child states. -/
@[ext]
structure TopDownTreeAutomaton (ι Q A : Type*) where
  /-- Set of local transitions `(q, a, c) ∈ Q × A × (ι → Q)` linking parent state `q`, vertex
  label `a`, and child-state assignment `c : ι → Q`. -/
  transitions : Set (Q × A × (ι → Q))

/-- Local transition predicate `𝒜.trans q a c`, holding iff `(q, a, c) ∈ 𝒜.transitions`. -/
@[expose] def TopDownTreeAutomaton.trans {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A)
    (q : Q) (a : A) (c : ι → Q) : Prop :=
  (q, a, c) ∈ 𝒜.transitions

/-- Membership in `𝒜.transitions` expressed via `𝒜.trans`. -/
@[simp, grind =]
theorem TopDownTreeAutomaton.mem_transitions_iff {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} {q : Q} {a : A} {c : ι → Q} :
    (q, a, c) ∈ 𝒜.transitions ↔ 𝒜.trans q a c := Iff.rfl

/-- Construct a `TopDownTreeAutomaton` from a ternary relation `R : Q → A → (ι → Q) → Prop`. -/
@[expose] def TopDownTreeAutomaton.ofRel {ι Q A : Type*} (R : Q → A → (ι → Q) → Prop) :
    TopDownTreeAutomaton ι Q A where
  transitions := {p | R p.1 p.2.1 p.2.2}

/-- Transitions of `TopDownTreeAutomaton.ofRel R`. -/
@[simp, grind =]
theorem TopDownTreeAutomaton.trans_ofRel {ι Q A : Type*} (R : Q → A → (ι → Q) → Prop)
    (q : Q) (a : A) (c : ι → Q) :
    (TopDownTreeAutomaton.ofRel R).trans q a c ↔ R q a c := Iff.rfl

/-- Extensionality of `TopDownTreeAutomaton` in terms of `trans`. -/
theorem TopDownTreeAutomaton.ext_trans {ι Q A : Type*}
    {𝒜₁ 𝒜₂ : TopDownTreeAutomaton ι Q A}
    (h : ∀ q a c, 𝒜₁.trans q a c ↔ 𝒜₂.trans q a c) : 𝒜₁ = 𝒜₂ :=
  TopDownTreeAutomaton.ext <| Set.ext fun ⟨q, a, c⟩ ↦ h q a c

/-- A state-labeled tree `u : FreeMonoid ι → Q` is a **computation tree** of `𝒜` on
`t : FreeMonoid ι → A` if `𝒜.trans (u w) (t w) (fun i ↦ u (w * FreeMonoid.of i))` holds at every
vertex `w : FreeMonoid ι`. -/
@[expose] def TopDownTreeAutomaton.IsComputationTree {ι Q A : Type*}
    (𝒜 : TopDownTreeAutomaton ι Q A) (t : FreeMonoid ι → A) (u : FreeMonoid ι → Q) : Prop :=
  ∀ w : FreeMonoid ι, 𝒜.trans (u w) (t w) (fun i ↦ u (w * FreeMonoid.of i))

/-- Definitional expansion of `TopDownTreeAutomaton.IsComputationTree`. -/
theorem TopDownTreeAutomaton.isComputationTree_def {ι Q A : Type*}
    (𝒜 : TopDownTreeAutomaton ι Q A) (t : FreeMonoid ι → A) (u : FreeMonoid ι → Q) :
    𝒜.IsComputationTree t u =
      ∀ w : FreeMonoid ι, 𝒜.trans (u w) (t w) (fun i ↦ u (w * FreeMonoid.of i)) := rfl

/-- Characterization of `𝒜.IsComputationTree t u`. -/
theorem TopDownTreeAutomaton.isComputationTree_iff {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} {t : FreeMonoid ι → A} {u : FreeMonoid ι → Q} :
    𝒜.IsComputationTree t u ↔
      ∀ w : FreeMonoid ι, 𝒜.trans (u w) (t w) (fun i ↦ u (w * FreeMonoid.of i)) := Iff.rfl

/-- Local transition condition at vertex `w` extracted from a computation tree `u` on `t`. -/
theorem TopDownTreeAutomaton.IsComputationTree.trans {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} {t : FreeMonoid ι → A} {u : FreeMonoid ι → Q}
    (hu : 𝒜.IsComputationTree t u) (w : FreeMonoid ι) :
    𝒜.trans (u w) (t w) (fun i ↦ u (w * FreeMonoid.of i)) :=
  hu w

/-- Shifting both a labeled tree `t` and a computation tree `u` by `w₀ : FreeMonoid ι` preserves
the computation-tree relation. -/
theorem TopDownTreeAutomaton.IsComputationTree.mulShift {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} {t : FreeMonoid ι → A} {u : FreeMonoid ι → Q}
    (hu : 𝒜.IsComputationTree t u) (w₀ : FreeMonoid ι) :
    𝒜.IsComputationTree (_root_.SymbolicDynamics.FullShift.mulShift w₀ t)
      (_root_.SymbolicDynamics.FullShift.mulShift w₀ u) := fun w ↦ by
  simpa only [mulShift_apply, mul_assoc] using hu (w₀ * w)

/-- A labeled tree `t : FreeMonoid ι → A` is **accepted** by `𝒜` if it admits at least one
computation tree `u : FreeMonoid ι → Q`. -/
@[expose] def TopDownTreeAutomaton.Accepts {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A)
    (t : FreeMonoid ι → A) : Prop :=
  ∃ u : FreeMonoid ι → Q, 𝒜.IsComputationTree t u

/-- Definitional expansion of `TopDownTreeAutomaton.Accepts`. -/
theorem TopDownTreeAutomaton.accepts_def {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A)
    (t : FreeMonoid ι → A) :
    𝒜.Accepts t = ∃ u : FreeMonoid ι → Q, 𝒜.IsComputationTree t u := rfl

/-- Characterization of `𝒜.Accepts t`. -/
theorem TopDownTreeAutomaton.accepts_iff {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    {t : FreeMonoid ι → A} :
    𝒜.Accepts t ↔ ∃ u : FreeMonoid ι → Q, 𝒜.IsComputationTree t u := Iff.rfl

/-- Any computation tree `u` on `t` witnesses that `t` is accepted by `𝒜`. -/
theorem TopDownTreeAutomaton.IsComputationTree.accepts {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} {t : FreeMonoid ι → A} {u : FreeMonoid ι → Q}
    (hu : 𝒜.IsComputationTree t u) : 𝒜.Accepts t :=
  ⟨u, hu⟩

/-- Acceptance by a top-down tree automaton is preserved under every shift `mulShift w₀`. -/
theorem TopDownTreeAutomaton.Accepts.mulShift {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    {t : FreeMonoid ι → A} (ht : 𝒜.Accepts t) (w₀ : FreeMonoid ι) :
    𝒜.Accepts (_root_.SymbolicDynamics.FullShift.mulShift w₀ t) :=
  let ⟨u, hu⟩ := ht
  ⟨_root_.SymbolicDynamics.FullShift.mulShift w₀ u, hu.mulShift w₀⟩

/-- A top-down tree automaton `𝒜` is **trim** if every state `q : Q` admits at least one valid
local transition `𝒜.trans q a c`. -/
@[expose] def TopDownTreeAutomaton.IsTrim {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A) :
    Prop :=
  ∀ q : Q, ∃ a c, 𝒜.trans q a c

/-- Definitional expansion of `TopDownTreeAutomaton.IsTrim`. -/
theorem TopDownTreeAutomaton.isTrim_def {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A) :
    𝒜.IsTrim = ∀ q : Q, ∃ a c, 𝒜.trans q a c := rfl

/-- Characterization of `𝒜.IsTrim`. -/
theorem TopDownTreeAutomaton.isTrim_iff {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A} :
    𝒜.IsTrim ↔ ∀ q : Q, ∃ a c, 𝒜.trans q a c := Iff.rfl

/-- Every state `q` of a trim automaton admits a local transition. -/
theorem TopDownTreeAutomaton.IsTrim.exists_trans {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    (h : 𝒜.IsTrim) (q : Q) : ∃ a c, 𝒜.trans q a c :=
  h q

/-- A top-down tree automaton `𝒜` is an **edge automaton** if each vertex label `a : A` uniquely
determines both the parent state `q` and the child-state tuple `c : ι → Q` in any valid
transition `𝒜.trans q a c`. -/
@[expose] def TopDownTreeAutomaton.IsEdgeAutomaton {ι Q A : Type*}
    (𝒜 : TopDownTreeAutomaton ι Q A) : Prop :=
  ∀ a q₁ c₁ q₂ c₂, 𝒜.trans q₁ a c₁ → 𝒜.trans q₂ a c₂ → q₁ = q₂ ∧ c₁ = c₂

/-- Definitional expansion of `TopDownTreeAutomaton.IsEdgeAutomaton`. -/
theorem TopDownTreeAutomaton.isEdgeAutomaton_def {ι Q A : Type*}
    (𝒜 : TopDownTreeAutomaton ι Q A) :
    𝒜.IsEdgeAutomaton =
      ∀ a q₁ c₁ q₂ c₂, 𝒜.trans q₁ a c₁ → 𝒜.trans q₂ a c₂ → q₁ = q₂ ∧ c₁ = c₂ := rfl

/-- Characterization of `𝒜.IsEdgeAutomaton`. -/
theorem TopDownTreeAutomaton.isEdgeAutomaton_iff {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} :
    𝒜.IsEdgeAutomaton ↔
      ∀ a q₁ c₁ q₂ c₂, 𝒜.trans q₁ a c₁ → 𝒜.trans q₂ a c₂ → q₁ = q₂ ∧ c₁ = c₂ := Iff.rfl

/-- In an edge tree automaton, two transitions sharing label `a` have identical parent and child
states. -/
theorem TopDownTreeAutomaton.IsEdgeAutomaton.eq_of_trans {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} (h : 𝒜.IsEdgeAutomaton) {a : A} {q₁ q₂ : Q}
    {c₁ c₂ : ι → Q} (h₁ : 𝒜.trans q₁ a c₁) (h₂ : 𝒜.trans q₂ a c₂) :
    q₁ = q₂ ∧ c₁ = c₂ :=
  h a q₁ c₁ q₂ c₂ h₁ h₂

/-- In an edge tree automaton, two transitions sharing label `a` have the same parent state. -/
theorem TopDownTreeAutomaton.IsEdgeAutomaton.state_eq_of_trans {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} (h : 𝒜.IsEdgeAutomaton) {a : A} {q₁ q₂ : Q}
    {c₁ c₂ : ι → Q} (h₁ : 𝒜.trans q₁ a c₁) (h₂ : 𝒜.trans q₂ a c₂) : q₁ = q₂ :=
  (h.eq_of_trans h₁ h₂).1

/-- In an edge tree automaton, two transitions sharing label `a` have the same child-state
tuple. -/
theorem TopDownTreeAutomaton.IsEdgeAutomaton.children_eq_of_trans {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} (h : 𝒜.IsEdgeAutomaton) {a : A} {q₁ q₂ : Q}
    {c₁ c₂ : ι → Q} (h₁ : 𝒜.trans q₁ a c₁) (h₂ : 𝒜.trans q₂ a c₂) : c₁ = c₂ :=
  (h.eq_of_trans h₁ h₂).2

/-- Every edge tree automaton admits at most one computation tree on a given labeled tree `t`. -/
theorem TopDownTreeAutomaton.IsEdgeAutomaton.unique_computationTree {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} (h : 𝒜.IsEdgeAutomaton) {t : FreeMonoid ι → A}
    {u₁ u₂ : FreeMonoid ι → Q} (hu₁ : 𝒜.IsComputationTree t u₁)
    (hu₂ : 𝒜.IsComputationTree t u₂) : u₁ = u₂ :=
  funext fun w ↦ h.state_eq_of_trans (hu₁ w) (hu₂ w)

end TreeAutomatonDefs

/-! ### Accepted tree-shift of a finite-state top-down tree automaton -/

section AcceptedTreeShift

private theorem isClosed_setOf_accepts {ι Q A : Type*} [Finite ι] [TopologicalSpace A]
    [DiscreteTopology A] [Finite Q] (𝒜 : TopDownTreeAutomaton ι Q A) :
    IsClosed {t : FreeMonoid ι → A | 𝒜.Accepts t} := by
  let instTopQ : TopologicalSpace Q := ⊥
  have instDiscQ : DiscreteTopology Q := ⟨rfl⟩
  have instCompQ : CompactSpace Q := Finite.compactSpace
  let C : Set ((FreeMonoid ι → A) × (FreeMonoid ι → Q)) :=
    {p | 𝒜.IsComputationTree p.1 p.2}
  have hC : IsClosed C := by
    have heq : C =
        ⋂ w : FreeMonoid ι,
          {p : (FreeMonoid ι → A) × (FreeMonoid ι → Q) |
            𝒜.trans (p.2 w) (p.1 w) (fun i ↦ p.2 (w * FreeMonoid.of i))} := by
      ext p
      simp [C, TopDownTreeAutomaton.isComputationTree_iff]
    rw [heq]
    refine isClosed_iInter fun w ↦ ?_
    let φ : (FreeMonoid ι → A) × (FreeMonoid ι → Q) → Q × A × (ι → Q) :=
      fun p ↦ (p.2 w, p.1 w, fun i ↦ p.2 (w * FreeMonoid.of i))
    have hφ : Continuous φ :=
      ((continuous_apply w).comp continuous_snd).prodMk
        (((continuous_apply w).comp continuous_fst).prodMk
          (continuous_pi fun i ↦ (continuous_apply (w * FreeMonoid.of i)).comp continuous_snd))
    exact (isClosed_discrete {x : Q × A × (ι → Q) | 𝒜.trans x.1 x.2.1 x.2.2}).preimage hφ
  have himg : Prod.fst '' C = {t : FreeMonoid ι → A | 𝒜.Accepts t} := by
    ext t
    simp [C, TopDownTreeAutomaton.accepts_iff]
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace C hC

/-- The **accepted tree-shift** `MulSubshift A (FreeMonoid ι)` of a finite-state top-down tree
automaton `𝒜` over a finite branching alphabet `ι` and discrete label alphabet `A`. -/
def TopDownTreeAutomaton.acceptedTreeShift {ι Q A : Type*} [Finite ι] [TopologicalSpace A]
    [DiscreteTopology A] [Finite Q] (𝒜 : TopDownTreeAutomaton ι Q A) :
    MulSubshift A (FreeMonoid ι) where
  carrier := {t : FreeMonoid ι → A | 𝒜.Accepts t}
  isClosed := isClosed_setOf_accepts 𝒜
  mapsTo w _ ht := ht.mulShift w

/-- The underlying configuration set of `𝒜.acceptedTreeShift` is `{t | 𝒜.Accepts t}`. -/
@[simp, norm_cast]
theorem TopDownTreeAutomaton.coe_acceptedTreeShift {ι Q A : Type*} [Finite ι]
    [TopologicalSpace A] [DiscreteTopology A] [Finite Q] (𝒜 : TopDownTreeAutomaton ι Q A) :
    ((𝒜.acceptedTreeShift : MulSubshift A (FreeMonoid ι)) : Set (FreeMonoid ι → A)) =
      {t : FreeMonoid ι → A | 𝒜.Accepts t} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Definitional expansion of `TopDownTreeAutomaton.acceptedTreeShift`. -/
theorem TopDownTreeAutomaton.acceptedTreeShift_def {ι Q A : Type*} [Finite ι]
    [TopologicalSpace A] [DiscreteTopology A] [Finite Q] (𝒜 : TopDownTreeAutomaton ι Q A) :
    𝒜.acceptedTreeShift =
      ⟨{t : FreeMonoid ι → A | 𝒜.Accepts t},
        𝒜.coe_acceptedTreeShift ▸ 𝒜.acceptedTreeShift.isClosed,
        fun w _ ht ↦ ht.mulShift w⟩ :=
  MulSubshift.ext fun _ ↦ Iff.rfl

/-- A labeled tree belongs to `𝒜.acceptedTreeShift` if and only if it is accepted by `𝒜`. -/
@[simp, grind =]
theorem TopDownTreeAutomaton.mem_acceptedTreeShift_iff {ι Q A : Type*} [Finite ι]
    [TopologicalSpace A] [DiscreteTopology A] [Finite Q] {𝒜 : TopDownTreeAutomaton ι Q A}
    {t : FreeMonoid ι → A} :
    t ∈ 𝒜.acceptedTreeShift ↔ 𝒜.Accepts t := Iff.rfl

end AcceptedTreeShift

/-! ### Trimming dead states -/

section Trimming

/-- A state `q : Q` of `𝒜` **can extend** to a full computation tree if there exist a labeled
tree `t : FreeMonoid ι → A` and a computation tree `u : FreeMonoid ι → Q` of `𝒜` on `t` with
root state `u 1 = q`. -/
@[expose] def TopDownTreeAutomaton.CanExtend {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A)
    (q : Q) : Prop :=
  ∃ (t : FreeMonoid ι → A) (u : FreeMonoid ι → Q), 𝒜.IsComputationTree t u ∧ u 1 = q

/-- Definitional expansion of `TopDownTreeAutomaton.CanExtend`. -/
theorem TopDownTreeAutomaton.canExtend_def {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A)
    (q : Q) :
    𝒜.CanExtend q =
      ∃ (t : FreeMonoid ι → A) (u : FreeMonoid ι → Q), 𝒜.IsComputationTree t u ∧ u 1 = q := rfl

/-- Characterization of `𝒜.CanExtend q`. -/
@[grind =]
theorem TopDownTreeAutomaton.canExtend_iff {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    {q : Q} :
    𝒜.CanExtend q ↔
      ∃ (t : FreeMonoid ι → A) (u : FreeMonoid ι → Q), 𝒜.IsComputationTree t u ∧ u 1 = q :=
  Iff.rfl

/-- Every state appearing at any vertex `w` of a computation tree can extend to a full computation
tree by shifting by `w`. -/
theorem TopDownTreeAutomaton.IsComputationTree.canExtend {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} {t : FreeMonoid ι → A} {u : FreeMonoid ι → Q}
    (hu : 𝒜.IsComputationTree t u) (w : FreeMonoid ι) : 𝒜.CanExtend (u w) :=
  ⟨_root_.SymbolicDynamics.FullShift.mulShift w t,
    _root_.SymbolicDynamics.FullShift.mulShift w u, hu.mulShift w, by simp⟩

/-- In a trim top-down tree automaton, every state `q : Q` extends to a full computation tree. -/
theorem TopDownTreeAutomaton.IsTrim.canExtend {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    (h : 𝒜.IsTrim) (q : Q) : 𝒜.CanExtend q := by
  classical
  choose a₀ c₀ htrans using h
  let u : FreeMonoid ι → Q := fun w ↦ w.toList.foldl c₀ q
  refine ⟨fun w ↦ a₀ (u w), u, fun w ↦ ?_, rfl⟩
  have hchild : (fun i ↦ u (w * FreeMonoid.of i)) = c₀ (u w) := by
    funext i
    simp [u, FreeMonoid.toList_mul, FreeMonoid.toList_of]
  rw [hchild]
  exact htrans (u w)

/-- A top-down tree automaton is trim if and only if every state extends to a full computation
tree. -/
theorem TopDownTreeAutomaton.isTrim_iff_forall_canExtend {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} :
    𝒜.IsTrim ↔ ∀ q : Q, 𝒜.CanExtend q := by
  refine ⟨fun h ↦ h.canExtend, fun h q ↦ ?_⟩
  obtain ⟨t, u, hu, hu1⟩ := h q
  exact ⟨t 1, fun i ↦ u (FreeMonoid.of i), by simpa [hu1] using hu 1⟩

/-- The **trimmed subautomaton** `𝒜.trim` obtained by restricting the state space of `𝒜` to the
subtype `{q : Q // 𝒜.CanExtend q}` of states extending to at least one full computation tree. -/
@[expose] def TopDownTreeAutomaton.trim {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A) :
    TopDownTreeAutomaton ι {q : Q // 𝒜.CanExtend q} A :=
  TopDownTreeAutomaton.ofRel fun q a c ↦ 𝒜.trans q.1 a (fun i ↦ (c i).1)

/-- Definitional expansion of `TopDownTreeAutomaton.trim`. -/
theorem TopDownTreeAutomaton.trim_def {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A) :
    𝒜.trim = TopDownTreeAutomaton.ofRel fun q a c ↦ 𝒜.trans q.1 a (fun i ↦ (c i).1) := rfl

/-- Characterization of transitions in `𝒜.trim`. -/
@[simp, grind =]
theorem TopDownTreeAutomaton.trim_trans_iff {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    {q : {q : Q // 𝒜.CanExtend q}} {a : A} {c : ι → {q : Q // 𝒜.CanExtend q}} :
    𝒜.trim.trans q a c ↔ 𝒜.trans q.1 a (fun i ↦ (c i).1) := Iff.rfl

/-- The trimmed automaton `𝒜.trim` is always trim. -/
theorem TopDownTreeAutomaton.isTrim_trim {ι Q A : Type*} (𝒜 : TopDownTreeAutomaton ι Q A) :
    𝒜.trim.IsTrim := by
  rintro ⟨q, t, u, hu, rfl⟩
  refine ⟨t 1, fun i ↦ ⟨u (FreeMonoid.of i), hu.canExtend (FreeMonoid.of i)⟩, ?_⟩
  simpa using hu 1

/-- Trimming preserves the edge-automaton property. -/
theorem TopDownTreeAutomaton.IsEdgeAutomaton.trim {ι Q A : Type*}
    {𝒜 : TopDownTreeAutomaton ι Q A} (h : 𝒜.IsEdgeAutomaton) :
    𝒜.trim.IsEdgeAutomaton := by
  intro a q₁ c₁ q₂ c₂ h₁ h₂
  obtain ⟨hq, hc⟩ := h.eq_of_trans h₁ h₂
  exact ⟨Subtype.ext hq, funext fun i ↦ Subtype.ext (congrFun hc i)⟩

/-- A labeled tree is accepted by `𝒜.trim` if and only if it is accepted by `𝒜`. -/
theorem TopDownTreeAutomaton.accepts_trim_iff {ι Q A : Type*} {𝒜 : TopDownTreeAutomaton ι Q A}
    {t : FreeMonoid ι → A} :
    𝒜.trim.Accepts t ↔ 𝒜.Accepts t := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun w ↦ (u w).1, fun w ↦ hu w⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  exact ⟨fun w ↦ ⟨u w, hu.canExtend w⟩, fun w ↦ hu w⟩

/-- Trimming preserves the accepted tree-shift of any finite-state top-down tree automaton. -/
@[simp]
theorem TopDownTreeAutomaton.acceptedTreeShift_trim {ι Q A : Type*} [Finite ι]
    [TopologicalSpace A] [DiscreteTopology A] [Finite Q] (𝒜 : TopDownTreeAutomaton ι Q A) :
    𝒜.trim.acceptedTreeShift = 𝒜.acceptedTreeShift :=
  MulSubshift.ext fun _ ↦ 𝒜.accepts_trim_iff

end Trimming

/-! ### Higher-block presentations of tree-shifts -/

section HigherBlockTreeShift

/-- The **height-`n` higher-block map** on labeled trees `FreeMonoid ι → A`, replacing the label
at each node `w` by the height-`n` prefix block `restrictBlock n (mulShift w t)`. -/
@[expose] def higherBlockTreeMap {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A) :
    FreeMonoid ι → (wordsLt ι n → A) :=
  fun w ↦ restrictBlock n (mulShift w t)

/-- Definitional expansion of `higherBlockTreeMap`. -/
theorem higherBlockTreeMap_def {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A) :
    higherBlockTreeMap n t = fun w ↦ restrictBlock n (mulShift w t) := rfl

/-- Nodewise evaluation of `higherBlockTreeMap n t` at `w`. -/
@[simp, grind =]
theorem higherBlockTreeMap_apply {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A)
    (w : FreeMonoid ι) :
    higherBlockTreeMap n t w = restrictBlock n (mulShift w t) := rfl

/-- Coordinatewise evaluation of `higherBlockTreeMap n t` at node `w` and relative word
`u : wordsLt ι n`. -/
theorem higherBlockTreeMap_apply_apply {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A)
    (w : FreeMonoid ι) (u : wordsLt ι n) :
    higherBlockTreeMap n t w u = t (w * u.1) := rfl

/-- `higherBlockTreeMap n` commutes with `mulShift w₀` for every `w₀ : FreeMonoid ι`. -/
theorem higherBlockTreeMap_mulShift {ι A : Type*} [Fintype ι] (n : ℕ) (w₀ : FreeMonoid ι)
    (t : FreeMonoid ι → A) :
    higherBlockTreeMap n (mulShift w₀ t) = mulShift w₀ (higherBlockTreeMap n t) :=
  funext fun _ ↦ funext fun _ ↦ by simp only [higherBlockTreeMap_apply_apply, mulShift_apply,
    mul_assoc]

/-- `higherBlockTreeMap n` is continuous for the product topologies on labeled trees. -/
@[fun_prop]
theorem continuous_higherBlockTreeMap {ι A : Type*} [Fintype ι] [TopologicalSpace A] (n : ℕ) :
    Continuous (higherBlockTreeMap (ι := ι) (A := A) n) :=
  continuous_pi fun w ↦ continuous_pi fun u ↦ continuous_apply (w * u.1)

/-- The **root-coordinate projection** inverting `higherBlockTreeMap n` when `0 < n`, extracting
the root value `s w ⟨1, one_mem_wordsLt hn⟩` at each node `w`. -/
@[expose] def higherBlockTreeProj {ι A : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (s : FreeMonoid ι → (wordsLt ι n → A)) : FreeMonoid ι → A :=
  fun w ↦ s w ⟨1, one_mem_wordsLt hn⟩

/-- Definitional expansion of `higherBlockTreeProj`. -/
theorem higherBlockTreeProj_def {ι A : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (s : FreeMonoid ι → (wordsLt ι n → A)) :
    higherBlockTreeProj hn s = fun w ↦ s w ⟨1, one_mem_wordsLt hn⟩ := rfl

/-- Pointwise evaluation of `higherBlockTreeProj hn s` at node `w`. -/
@[simp, grind =]
theorem higherBlockTreeProj_apply {ι A : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (s : FreeMonoid ι → (wordsLt ι n → A)) (w : FreeMonoid ι) :
    higherBlockTreeProj hn s w = s w ⟨1, one_mem_wordsLt hn⟩ := rfl

/-- `higherBlockTreeProj hn` is a left inverse to `higherBlockTreeMap n` for `0 < n`. -/
@[simp]
theorem higherBlockTreeProj_higherBlockTreeMap {ι A : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (t : FreeMonoid ι → A) :
    higherBlockTreeProj hn (higherBlockTreeMap n t) = t :=
  funext fun w ↦ by simp [higherBlockTreeMap_apply_apply]

/-- `higherBlockTreeProj hn` commutes with `mulShift w₀` for every `w₀ : FreeMonoid ι`. -/
theorem higherBlockTreeProj_mulShift {ι A : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (w₀ : FreeMonoid ι) (s : FreeMonoid ι → (wordsLt ι n → A)) :
    higherBlockTreeProj hn (mulShift w₀ s) = mulShift w₀ (higherBlockTreeProj hn s) := rfl

/-- `higherBlockTreeProj hn` is continuous for the product topologies. -/
@[fun_prop]
theorem continuous_higherBlockTreeProj {ι A : Type*} [Fintype ι] [TopologicalSpace A] {n : ℕ}
    (hn : 0 < n) :
    Continuous (higherBlockTreeProj (ι := ι) (A := A) hn) :=
  continuous_pi fun w ↦
    (continuous_apply (⟨1, one_mem_wordsLt hn⟩ : wordsLt ι n)).comp (continuous_apply w)

private theorem isClosed_range_higherBlockTreeMap {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n) :
    IsClosed (range (fun x : X ↦ higherBlockTreeMap n x.1)) := by
  have heq :
      range (fun x : X ↦ higherBlockTreeMap n x.1) =
        (higherBlockTreeProj hn) ⁻¹' (X : Set (FreeMonoid ι → A)) ∩
          {s | higherBlockTreeMap n (higherBlockTreeProj hn s) = s} := by
    ext s
    simp only [mem_range, Subtype.exists, mem_inter_iff, mem_preimage, SetLike.mem_coe,
      mem_ofPred_eq]
    refine ⟨?_, fun ⟨hproj, hmap⟩ ↦ ⟨higherBlockTreeProj hn s, hproj, hmap⟩⟩
    rintro ⟨t, htX, rfl⟩
    rw [higherBlockTreeProj_higherBlockTreeMap hn t]
    exact ⟨htX, rfl⟩
  rw [heq]
  exact (X.isClosed.preimage (continuous_higherBlockTreeProj hn)).inter
    (isClosed_eq ((continuous_higherBlockTreeMap n).comp (continuous_higherBlockTreeProj hn))
      continuous_id)

/-- The **height-`n` higher-block tree-shift** `MulSubshift (wordsLt ι n → A) (FreeMonoid ι)`
associated to a tree-shift `X` for `0 < n`, consisting of all `higherBlockTreeMap n t` for
`t ∈ X`. -/
def higherBlockTreeShift {ι A : Type*} [Fintype ι] [TopologicalSpace A] [DiscreteTopology A]
    (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n) :
    MulSubshift (wordsLt ι n → A) (FreeMonoid ι) where
  carrier := range (fun x : X ↦ higherBlockTreeMap n x.1)
  isClosed := isClosed_range_higherBlockTreeMap X hn
  mapsTo w := by
    rintro _ ⟨x, rfl⟩
    exact ⟨X.restrictShift w x, higherBlockTreeMap_mulShift n w x.1⟩

/-- The underlying configuration set of `higherBlockTreeShift X hn` is
`range (fun x : X ↦ higherBlockTreeMap n x.1)`. -/
@[simp, norm_cast]
theorem coe_higherBlockTreeShift {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n) :
    ((higherBlockTreeShift X hn : MulSubshift (wordsLt ι n → A) (FreeMonoid ι)) :
      Set (FreeMonoid ι → (wordsLt ι n → A))) =
      range (fun x : X ↦ higherBlockTreeMap n x.1) :=
  Set.ext fun _ ↦ Iff.rfl

/-- Definitional expansion of `higherBlockTreeShift`. -/
theorem higherBlockTreeShift_def {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n) :
    higherBlockTreeShift X hn =
      ⟨range (fun x : X ↦ higherBlockTreeMap n x.1),
        coe_higherBlockTreeShift X hn ▸ (higherBlockTreeShift X hn).isClosed,
        by
          rintro w _ ⟨x, rfl⟩
          exact ⟨X.restrictShift w x, higherBlockTreeMap_mulShift n w x.1⟩⟩ :=
  MulSubshift.ext fun _ ↦ Iff.rfl

/-- A block-labeled tree `s` belongs to `higherBlockTreeShift X hn` if and only if
`s = higherBlockTreeMap n t` for some `t ∈ X`. -/
@[grind =]
theorem mem_higherBlockTreeShift_iff {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] {X : MulSubshift A (FreeMonoid ι)} {n : ℕ} {hn : 0 < n}
    {s : FreeMonoid ι → (wordsLt ι n → A)} :
    s ∈ higherBlockTreeShift X hn ↔ ∃ t ∈ X, higherBlockTreeMap n t = s := by
  change s ∈ range (fun x : X ↦ higherBlockTreeMap n x.1) ↔ _
  simp only [mem_range, Subtype.exists, exists_prop]

/-- Every labeled tree `t ∈ X` maps into `higherBlockTreeShift X hn` under
`higherBlockTreeMap n`. -/
theorem higherBlockTreeMap_mem_higherBlockTreeShift {ι A : Type*} [Fintype ι]
    [TopologicalSpace A] [DiscreteTopology A] {X : MulSubshift A (FreeMonoid ι)}
    {n : ℕ} (hn : 0 < n) {t : FreeMonoid ι → A} (ht : t ∈ X) :
    higherBlockTreeMap n t ∈ higherBlockTreeShift X hn :=
  mem_higherBlockTreeShift_iff.mpr ⟨t, ht, rfl⟩

/-- The canonical topological conjugacy `MulSubshiftEquiv X (higherBlockTreeShift X hn)` between a
tree-shift `X` and its height-`n` higher-block presentation (`0 < n`). -/
@[expose] def higherBlockTreeEquiv {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n) :
    MulSubshiftEquiv X (higherBlockTreeShift X hn) :=
  let e : X ≃ higherBlockTreeShift X hn :=
    { toFun := fun x ↦
        ⟨higherBlockTreeMap n x.1, higherBlockTreeMap_mem_higherBlockTreeShift hn x.2⟩
      invFun := fun s ↦
        ⟨higherBlockTreeProj hn s.1, by
          obtain ⟨t, htX, hts⟩ := mem_higherBlockTreeShift_iff.mp s.2
          rw [← hts, higherBlockTreeProj_higherBlockTreeMap]
          exact htX⟩
      left_inv := fun x ↦ Subtype.ext (higherBlockTreeProj_higherBlockTreeMap hn x.1)
      right_inv := fun s ↦ Subtype.ext <| by
        obtain ⟨t, _, hts⟩ := mem_higherBlockTreeShift_iff.mp s.2
        change higherBlockTreeMap n (higherBlockTreeProj hn s.1) = s.1
        rw [← hts, higherBlockTreeProj_higherBlockTreeMap] }
  MulSubshiftEquiv.ofEquiv e
    (((continuous_higherBlockTreeMap n).comp continuous_subtype_val).subtype_mk _)
    (((continuous_higherBlockTreeProj hn).comp continuous_subtype_val).subtype_mk _)
    fun w x ↦ Subtype.ext (higherBlockTreeMap_mulShift n w x.1)

/-- Forward evaluation of `higherBlockTreeEquiv X hn` on underlying trees. -/
@[simp, grind =]
theorem coe_higherBlockTreeEquiv_apply {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n) (x : X) :
    ((higherBlockTreeEquiv X hn x : higherBlockTreeShift X hn) :
      FreeMonoid ι → (wordsLt ι n → A)) = higherBlockTreeMap n x.1 := rfl

/-- Inverse evaluation of `(higherBlockTreeEquiv X hn).symm` on underlying trees. -/
@[simp, grind =]
theorem coe_higherBlockTreeEquiv_symm_apply {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (hn : 0 < n)
    (s : higherBlockTreeShift X hn) :
    (((higherBlockTreeEquiv X hn).symm s : X) : FreeMonoid ι → A) =
      higherBlockTreeProj hn s.1 := rfl

end HigherBlockTreeShift

/-! ### Conjugacy of tree-shifts of finite type to edge tree-shifts -/

section TreeSFTToEdgeAutomaton

universe u v

private def blockOverlapAutomaton {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) (n : ℕ) :
    TopDownTreeAutomaton ι (blocksOfHeight X n) (blocksOfHeight X (n + 1)) :=
  TopDownTreeAutomaton.ofRel fun q b c ↦
    (∀ u : wordsLt ι n, q.1 u = b.1 ⟨u.1, wordsLt_mono (Nat.le_succ n) u.2⟩) ∧
      ∀ (i : ι) (u : wordsLt ι n),
        (c i).1 u = b.1 ⟨FreeMonoid.of i * u.1, of_mul_mem_wordsLt_succ.mpr u.2⟩

private theorem blockOverlapAutomaton_isEdgeAutomaton {ι A : Type*} [Fintype ι]
    [TopologicalSpace A] (X : MulSubshift A (FreeMonoid ι)) (n : ℕ) :
    (blockOverlapAutomaton X n).IsEdgeAutomaton := by
  rintro b q₁ c₁ q₂ c₂ ⟨hq₁, hc₁⟩ ⟨hq₂, hc₂⟩
  refine ⟨Subtype.ext (funext fun u ↦ (hq₁ u).trans (hq₂ u).symm), funext fun i ↦ ?_⟩
  exact Subtype.ext (funext fun u ↦ (hc₁ i u).trans (hc₂ i u).symm)

private theorem blockOverlapAutomaton_isTrim {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) (n : ℕ) :
    (blockOverlapAutomaton X n).IsTrim := by
  rintro ⟨q, t, htX, rfl⟩
  refine ⟨⟨restrictBlock (n + 1) t, ⟨t, htX, rfl⟩⟩,
    fun i ↦ ⟨restrictBlock n (mulShift (FreeMonoid.of i) t),
      ⟨mulShift (FreeMonoid.of i) t, X.mapsTo (FreeMonoid.of i) htX, rfl⟩⟩, ?_, ?_⟩
  · intro u
    rfl
  · intro i u
    rfl

private theorem blockOverlapAutomaton_extract_eq {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    {X : MulSubshift A (FreeMonoid ι)} {n : ℕ}
    {s : FreeMonoid ι → blocksOfHeight X (n + 1)} {u : FreeMonoid ι → blocksOfHeight X n}
    (hu : (blockOverlapAutomaton X n).IsComputationTree s u) :
    ∀ (w : FreeMonoid ι) (v : wordsLt ι (n + 1)),
      (s (w * v.1)).1 ⟨1, one_mem_wordsLt (Nat.succ_pos n)⟩ = (s w).1 v := by
  intro w ⟨v, hv⟩
  rcases v with ⟨l⟩
  induction l generalizing w with
  | nil =>
    have h1 : FreeMonoid.ofList ([] : List ι) = 1 := rfl
    simp only [h1, mul_one]
  | cons i l ih =>
    have hcons : FreeMonoid.ofList (i :: l) = FreeMonoid.of i * FreeMonoid.ofList l :=
      FreeMonoid.ofList_cons i l
    have hv' : FreeMonoid.ofList l ∈ wordsLt ι n := by
      rw [← of_mul_mem_wordsLt_succ, ← hcons]
      exact hv
    have hv'_succ : FreeMonoid.ofList l ∈ wordsLt ι (n + 1) :=
      wordsLt_mono (Nat.le_succ n) hv'
    have h_ih := ih (w * FreeMonoid.of i) hv'_succ
    have h_parent :
        (s (w * FreeMonoid.of i)).1 ⟨FreeMonoid.ofList l, hv'_succ⟩ =
          (u (w * FreeMonoid.of i)).1 ⟨FreeMonoid.ofList l, hv'⟩ :=
      ((hu (w * FreeMonoid.of i)).1 ⟨FreeMonoid.ofList l, hv'⟩).symm
    have h_child :
        (u (w * FreeMonoid.of i)).1 ⟨FreeMonoid.ofList l, hv'⟩ =
          (s w).1 ⟨FreeMonoid.ofList (i :: l), hv⟩ := by
      simpa only [hcons] using (hu w).2 i ⟨FreeMonoid.ofList l, hv'⟩
    calc
      (s (w * FreeMonoid.ofList (i :: l))).1 ⟨1, one_mem_wordsLt (Nat.succ_pos n)⟩
          = (s ((w * FreeMonoid.of i) * FreeMonoid.ofList l)).1
              ⟨1, one_mem_wordsLt (Nat.succ_pos n)⟩ := by
            simp only [hcons, mul_assoc]
      _ = (s (w * FreeMonoid.of i)).1 ⟨FreeMonoid.ofList l, hv'_succ⟩ := h_ih
      _ = (u (w * FreeMonoid.of i)).1 ⟨FreeMonoid.ofList l, hv'⟩ := h_parent
      _ = (s w).1 ⟨FreeMonoid.ofList (i :: l), hv⟩ := h_child

private theorem accepts_blockOverlapAutomaton_iff {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    {X : MulSubshift A (FreeMonoid ι)} {n : ℕ}
    (hchar : ∀ t : FreeMonoid ι → A,
      t ∈ X ↔ ∀ w : FreeMonoid ι, restrictBlock n (mulShift w t) ∈ blocksOfHeight X n)
    (s : FreeMonoid ι → blocksOfHeight X (n + 1)) :
    (blockOverlapAutomaton X n).Accepts s ↔
      ∃ t ∈ X, higherBlockTreeMap (n + 1) t = fun w ↦ (s w).1 := by
  constructor
  · rintro ⟨u, hu⟩
    let t : FreeMonoid ι → A := higherBlockTreeProj (Nat.succ_pos n) (fun w ↦ (s w).1)
    have hmap : higherBlockTreeMap (n + 1) t = fun w ↦ (s w).1 := by
      funext w v
      exact blockOverlapAutomaton_extract_eq hu w v
    have htX : t ∈ X := by
      rw [hchar t]
      intro w
      have hblk : restrictBlock n (mulShift w t) = (u w).1 := by
        funext v
        have hv1 : restrictBlock n (mulShift w t) v =
            (s w).1 ⟨v.1, wordsLt_mono (Nat.le_succ n) v.2⟩ :=
          congrFun (congrFun hmap w) ⟨v.1, wordsLt_mono (Nat.le_succ n) v.2⟩
        exact hv1.trans ((hu w).1 v).symm
      rw [hblk]
      exact (u w).2
    exact ⟨t, htX, hmap⟩
  · rintro ⟨t, htX, hmap⟩
    refine ⟨fun w ↦ ⟨restrictBlock n (mulShift w t), ⟨mulShift w t, X.mapsTo w htX, rfl⟩⟩,
      fun w ↦ ⟨fun v ↦ ?_, fun i v ↦ ?_⟩⟩
    · have hv1 : restrictBlock n (mulShift w t) v =
          (s w).1 ⟨v.1, wordsLt_mono (Nat.le_succ n) v.2⟩ :=
        congrFun (congrFun hmap w) ⟨v.1, wordsLt_mono (Nat.le_succ n) v.2⟩
      exact hv1
    · have hv2 : t (w * (FreeMonoid.of i * v.1)) =
          (s w).1 ⟨FreeMonoid.of i * v.1, of_mul_mem_wordsLt_succ.mpr v.2⟩ :=
        congrFun (congrFun hmap w) ⟨FreeMonoid.of i * v.1, of_mul_mem_wordsLt_succ.mpr v.2⟩
      simpa only [restrictBlock_apply, mulShift_apply, mul_assoc] using hv2

private def blockOverlapEquiv {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {X : MulSubshift A (FreeMonoid ι)} {n : ℕ}
    (hchar : ∀ t : FreeMonoid ι → A,
      t ∈ X ↔ ∀ w : FreeMonoid ι, restrictBlock n (mulShift w t) ∈ blocksOfHeight X n) :
    MulSubshiftEquiv (higherBlockTreeShift X (Nat.succ_pos n))
      (blockOverlapAutomaton X n).acceptedTreeShift :=
  MulSubshiftEquiv.ofEquiv
    { toFun := fun y : higherBlockTreeShift X (Nat.succ_pos n) ↦
        (⟨fun w ↦ ⟨y.1 w, by
            obtain ⟨t, htX, hty⟩ := mem_higherBlockTreeShift_iff.mp y.2
            rw [← hty]
            exact ⟨mulShift w t, X.mapsTo w htX, rfl⟩⟩,
          TopDownTreeAutomaton.mem_acceptedTreeShift_iff.mpr <|
            (accepts_blockOverlapAutomaton_iff hchar _).mpr
              (mem_higherBlockTreeShift_iff.mp y.2)⟩ :
          (blockOverlapAutomaton X n).acceptedTreeShift)
      invFun := fun s : (blockOverlapAutomaton X n).acceptedTreeShift ↦
        ⟨fun w ↦ (s.1 w).1,
          mem_higherBlockTreeShift_iff.mpr <|
            (accepts_blockOverlapAutomaton_iff hchar s.1).mp
              (TopDownTreeAutomaton.mem_acceptedTreeShift_iff.mp s.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
    ((continuous_pi fun w ↦
        ((continuous_apply w).comp continuous_subtype_val).subtype_mk _).subtype_mk _)
    ((continuous_pi fun w ↦
        continuous_subtype_val.comp ((continuous_apply w).comp continuous_subtype_val)).subtype_mk
      _)
    fun _ _ ↦ Subtype.ext rfl

/-- Every tree-shift of finite type `X : MulSubshift A (FreeMonoid ι)` over a finite branching
alphabet `ι` and finite discrete label alphabet `A` is topologically conjugate to the accepted
tree-shift of a trim finite-state edge tree automaton. -/
theorem MulSubshift.IsOfFiniteType.exists_edgeTreeAutomaton_conjugacy {ι : Type u} {A : Type v}
    [Finite ι] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {X : MulSubshift A (FreeMonoid ι)} (hX : X.IsOfFiniteType) :
    ∃ (k : ℕ) (_ : 0 < k) (B : Type (max u v)) (_ : TopologicalSpace B)
      (_ : DiscreteTopology B) (_ : Finite B) (Q : Type (max u v)) (_ : Finite Q)
      (𝒜 : TopDownTreeAutomaton ι Q B),
      𝒜.IsTrim ∧ 𝒜.IsEdgeAutomaton ∧ Nonempty (MulSubshiftEquiv X 𝒜.acceptedTreeShift) := by
  let instFintypeIota := Fintype.ofFinite ι
  obtain ⟨n, _, hchar⟩ :=
    MulSubshift.isOfFiniteType_freeMonoid_iff_exists_blocksOfHeight.mp hX
  let B : Type (max u v) := blocksOfHeight X (n + 1)
  let Q : Type (max u v) := blocksOfHeight X n
  let 𝒜 : TopDownTreeAutomaton ι Q B := blockOverlapAutomaton X n
  exact ⟨n + 1, Nat.succ_pos n, B, inferInstance, inferInstance, Subtype.finite, Q,
    Subtype.finite, 𝒜, blockOverlapAutomaton_isTrim X n, blockOverlapAutomaton_isEdgeAutomaton X n,
    ⟨(higherBlockTreeEquiv X (Nat.succ_pos n)).trans (blockOverlapEquiv hchar)⟩⟩

end TreeSFTToEdgeAutomaton

/-! ### Non-vacuity witnesses on `Bool` -/

section TreeAutomatonWitnesses

/-- The canonical two-state top-down tree automaton on `FreeMonoid Bool → Bool` accepting
`goldenMeanTreeShift`: each vertex state records its own `Bool` label, and a `true` state
forces both children to have state `false`. -/
@[expose] def goldenMeanTreeAutomaton : TopDownTreeAutomaton Bool Bool Bool :=
  TopDownTreeAutomaton.ofRel fun q a c ↦ q = a ∧ (q = true → ∀ i : Bool, c i = false)

/-- Definitional expansion of `goldenMeanTreeAutomaton`. -/
theorem goldenMeanTreeAutomaton_def :
    goldenMeanTreeAutomaton =
      TopDownTreeAutomaton.ofRel fun q a c ↦ q = a ∧ (q = true → ∀ i : Bool, c i = false) :=
  rfl

/-- Characterization of transitions in `goldenMeanTreeAutomaton`. -/
@[grind =]
theorem goldenMeanTreeAutomaton_trans_iff (q a : Bool) (c : Bool → Bool) :
    goldenMeanTreeAutomaton.trans q a c ↔ q = a ∧ (q = true → ∀ i : Bool, c i = false) :=
  Iff.rfl

/-- `goldenMeanTreeAutomaton` is trim. -/
theorem goldenMeanTreeAutomaton_isTrim : goldenMeanTreeAutomaton.IsTrim := fun q ↦
  ⟨q, fun _ ↦ false, rfl, fun _ _ ↦ rfl⟩

/-- A binary labeled tree belongs to `goldenMeanTreeAutomaton.acceptedTreeShift` if and only if
it belongs to `goldenMeanTreeShift`. -/
theorem mem_acceptedTreeShift_goldenMeanTreeAutomaton_iff {t : FreeMonoid Bool → Bool} :
    t ∈ goldenMeanTreeAutomaton.acceptedTreeShift ↔ t ∈ goldenMeanTreeShift := by
  rw [TopDownTreeAutomaton.mem_acceptedTreeShift_iff, TopDownTreeAutomaton.accepts_iff,
    mem_goldenMeanTreeShift_iff]
  constructor
  · rintro ⟨u, hu⟩ w i ⟨hw, hwi⟩
    obtain ⟨h1, h2⟩ := hu w
    obtain ⟨h1i, _⟩ := hu (w * FreeMonoid.of i)
    have huw : u w = true := h1.trans hw
    have huwi : u (w * FreeMonoid.of i) = false := h2 huw i
    exact Bool.false_ne_true (huwi.symm.trans (h1i.trans hwi))
  · intro ht
    refine ⟨t, fun w ↦ ⟨rfl, fun hw i ↦ ?_⟩⟩
    dsimp only
    cases hci : t (w * FreeMonoid.of i) with
    | false => rfl
    | true => exact (ht w i ⟨hw, hci⟩).elim

/-- The accepted tree-shift of `goldenMeanTreeAutomaton` equals `goldenMeanTreeShift`. -/
@[simp]
theorem acceptedTreeShift_goldenMeanTreeAutomaton :
    goldenMeanTreeAutomaton.acceptedTreeShift = goldenMeanTreeShift :=
  MulSubshift.ext fun _ ↦ mem_acceptedTreeShift_goldenMeanTreeAutomaton_iff

/-- Admissible golden-mean parent-child edge triples `(parent, leftChild, rightChild)` in `Bool`
with no adjacent `true` labels. -/
@[ext]
structure GoldenMeanEdgeLabel where
  /-- Parent vertex label. -/
  parent : Bool
  /-- Left (`false`) child vertex label. -/
  leftChild : Bool
  /-- Right (`true`) child vertex label. -/
  rightChild : Bool
  /-- Parent and left child are not both `true`. -/
  not_parent_leftChild : ¬ (parent = true ∧ leftChild = true)
  /-- Parent and right child are not both `true`. -/
  not_parent_rightChild : ¬ (parent = true ∧ rightChild = true)

/-- Discrete topology on `GoldenMeanEdgeLabel`. -/
instance instTopologicalSpaceGoldenMeanEdgeLabel :
    TopologicalSpace GoldenMeanEdgeLabel := ⊥

/-- `GoldenMeanEdgeLabel` carries the discrete topology. -/
instance instDiscreteTopologyGoldenMeanEdgeLabel :
    DiscreteTopology GoldenMeanEdgeLabel := ⟨rfl⟩

/-- `GoldenMeanEdgeLabel` is finite. -/
instance instFiniteGoldenMeanEdgeLabel : Finite GoldenMeanEdgeLabel :=
  Finite.of_injective
    (fun b : GoldenMeanEdgeLabel ↦ (b.parent, b.leftChild, b.rightChild))
    fun _ _ h ↦ GoldenMeanEdgeLabel.ext (congrArg Prod.fst h)
      (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h)

/-- A two-state trim edge tree automaton over `GoldenMeanEdgeLabel` whose edge labels encode
parent and left/right child states of golden-mean trees. -/
@[expose] def goldenMeanEdgeAutomaton : TopDownTreeAutomaton Bool Bool GoldenMeanEdgeLabel :=
  TopDownTreeAutomaton.ofRel
    fun q b c ↦ q = b.parent ∧ c false = b.leftChild ∧ c true = b.rightChild

/-- Definitional expansion of `goldenMeanEdgeAutomaton`. -/
theorem goldenMeanEdgeAutomaton_def :
    goldenMeanEdgeAutomaton =
      TopDownTreeAutomaton.ofRel
        fun q b c ↦ q = b.parent ∧ c false = b.leftChild ∧ c true = b.rightChild := rfl

/-- Characterization of transitions in `goldenMeanEdgeAutomaton`. -/
@[grind =]
theorem goldenMeanEdgeAutomaton_trans_iff (q : Bool) (b : GoldenMeanEdgeLabel)
    (c : Bool → Bool) :
    goldenMeanEdgeAutomaton.trans q b c ↔
      q = b.parent ∧ c false = b.leftChild ∧ c true = b.rightChild := Iff.rfl

/-- Any transition of `goldenMeanEdgeAutomaton` has parent state equal to `b.parent`. -/
theorem goldenMeanEdgeAutomaton_trans_parent {q : Bool} {b : GoldenMeanEdgeLabel}
    {c : Bool → Bool} (h : goldenMeanEdgeAutomaton.trans q b c) : q = b.parent :=
  h.1

/-- Any transition of `goldenMeanEdgeAutomaton` has `false`-child state equal to `b.leftChild`. -/
theorem goldenMeanEdgeAutomaton_trans_leftChild {q : Bool} {b : GoldenMeanEdgeLabel}
    {c : Bool → Bool} (h : goldenMeanEdgeAutomaton.trans q b c) : c false = b.leftChild :=
  h.2.1

/-- Any transition of `goldenMeanEdgeAutomaton` has `true`-child state equal to `b.rightChild`. -/
theorem goldenMeanEdgeAutomaton_trans_rightChild {q : Bool} {b : GoldenMeanEdgeLabel}
    {c : Bool → Bool} (h : goldenMeanEdgeAutomaton.trans q b c) : c true = b.rightChild :=
  h.2.2

/-- `goldenMeanEdgeAutomaton` is an edge tree automaton. -/
theorem goldenMeanEdgeAutomaton_isEdgeAutomaton : goldenMeanEdgeAutomaton.IsEdgeAutomaton := by
  rintro b q₁ c₁ q₂ c₂ ⟨hq₁, hf₁, ht₁⟩ ⟨hq₂, hf₂, ht₂⟩
  refine ⟨hq₁.trans hq₂.symm, funext fun i ↦ ?_⟩
  cases i
  · exact hf₁.trans hf₂.symm
  · exact ht₁.trans ht₂.symm

/-- `goldenMeanEdgeAutomaton` is trim. -/
theorem goldenMeanEdgeAutomaton_isTrim : goldenMeanEdgeAutomaton.IsTrim := fun q ↦
  ⟨⟨q, false, false, by simp, by simp⟩, fun _ ↦ false, rfl, rfl, rfl⟩

/-- Non-vacuity witness: there exists a trim finite-state edge tree automaton over `Bool`
branching whose accepted tree-shift is nonempty (`⊥ < 𝒜.acceptedTreeShift`). -/
theorem exists_trim_isEdgeAutomaton_nonempty :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
      (𝒜 : TopDownTreeAutomaton Bool Bool B),
      𝒜.IsTrim ∧ 𝒜.IsEdgeAutomaton ∧ ⊥ < 𝒜.acceptedTreeShift := by
  refine ⟨GoldenMeanEdgeLabel, inferInstance, inferInstance, inferInstance,
    goldenMeanEdgeAutomaton, goldenMeanEdgeAutomaton_isTrim,
    goldenMeanEdgeAutomaton_isEdgeAutomaton, ?_⟩
  refine bot_lt_iff_ne_bot.mpr <| MulSubshift.coe_nonempty.mp ?_
  let b₀ : GoldenMeanEdgeLabel := ⟨false, false, false, by simp, by simp⟩
  refine ⟨fun _ ↦ b₀, ?_⟩
  rw [SetLike.mem_coe, TopDownTreeAutomaton.mem_acceptedTreeShift_iff,
    TopDownTreeAutomaton.accepts_iff]
  exact ⟨fun _ ↦ false, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

end TreeAutomatonWitnesses

end PaperLib.SymbolicDynamics.FullShift
