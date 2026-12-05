module

public import PaperLib.Optimization.DecisionDiagram.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic

/-!
# Multivalued Decision Diagrams: Label Domains, Exact Cutsets, Node Splitting, and Arc Filtering

Reusable separation and refinement infrastructure for multivalued decision diagrams (`MDD`):
top-down and bottom-up variable-label domains (`someDown`, `allDown`, `someUp`, `allUp`),
sequencing-exact nodes and exact cutsets, cutset solution and shortest-path decompositions,
unfiltered node splitting with exact path/weight invariance, and sound arc filtering.

## Main declarations

- `Optimization.DecisionDiagram.MDD.someDown`, `Optimization.DecisionDiagram.MDD.allDown`,
  `Optimization.DecisionDiagram.MDD.someUp`, `Optimization.DecisionDiagram.MDD.allUp`.
- `Optimization.DecisionDiagram.MDD.IsSeqExactNode`,
  `Optimization.DecisionDiagram.MDD.isSeqExactNode_iff`,
  `Optimization.DecisionDiagram.MDD.isSeqExactNode_iff_forall_ancestors`,
  `Optimization.DecisionDiagram.MDD.selectSplitNodes`.
- `Optimization.DecisionDiagram.MDD.IsCutset`, `Optimization.DecisionDiagram.MDD.IsExactCutset`,
  `Optimization.DecisionDiagram.MDD.isExactCutset_singleton_rootNode`,
  `Optimization.DecisionDiagram.MDD.IsCutset.sol_eq_biUnion`,
  `Optimization.DecisionDiagram.MDD.IsCutset.shortestValue_eq_inf`.
- `Optimization.DecisionDiagram.MDD.freshId1`, `Optimization.DecisionDiagram.MDD.freshId2`,
  `Optimization.DecisionDiagram.MDD.splitNode`,
  `Optimization.DecisionDiagram.MDD.splitNode_isWellFormed`,
  `Optimization.DecisionDiagram.MDD.splitNode_exists_path_iff`,
  `Optimization.DecisionDiagram.MDD.splitNode_sol`,
  `Optimization.DecisionDiagram.MDD.splitNode_solFn`,
  `Optimization.DecisionDiagram.MDD.splitNode_shortestValue`,
  `Optimization.DecisionDiagram.MDD.splitNode_isRelaxed`,
  `Optimization.DecisionDiagram.MDD.splitNode_isExact`,
  `Optimization.DecisionDiagram.MDD.splitNode_mem_allDown_pos`.
- `Optimization.DecisionDiagram.MDD.filterArcs`, `Optimization.DecisionDiagram.MDD.PathKept`,
  `Optimization.DecisionDiagram.MDD.IsSoundArcFilter`,
  `Optimization.DecisionDiagram.MDD.filterArcs_isWellFormed`,
  `Optimization.DecisionDiagram.MDD.filterArcs_sol_subset`,
  `Optimization.DecisionDiagram.MDD.shortestValue_le_filterArcs`,
  `Optimization.DecisionDiagram.MDD.IsSoundArcFilter.filterArcs_isRelaxed`.
- `Optimization.DecisionDiagram.sampleSplitMDD`, `Optimization.DecisionDiagram.sampleRefinedMDD`,
  `Optimization.DecisionDiagram.exists_nontrivial_split_filter_strengthening`.
-/

@[expose] public section

namespace Optimization.DecisionDiagram

namespace MDD

/-! ### Top-Down and Bottom-Up Label Domains -/

section LabelDomains
variable {n : ℕ} {L K : Type*}

/-- Top-down existential label domain `Some_u^↓`: labels occurring on at least one directed walk
from `M.rootNode` to `u`. -/
def someDown (M : MDD n L K) (u : M.Vertex) : Set L :=
  { l | ∃ p : Quiver.Path M.rootNode u, l ∈ M.pathLabels p }

/-- Top-down universal label domain `All_u^↓`: labels occurring on every directed walk from
`M.rootNode` to `u`. -/
def allDown (M : MDD n L K) (u : M.Vertex) : Set L :=
  { l | ∀ p : Quiver.Path M.rootNode u, l ∈ M.pathLabels p }

/-- Bottom-up existential label domain `Some_u^↑`: labels occurring on at least one directed walk
from `u` to `M.termNode`. -/
def someUp (M : MDD n L K) (u : M.Vertex) : Set L :=
  { l | ∃ q : Quiver.Path u M.termNode, l ∈ M.pathLabels q }

/-- Bottom-up universal label domain `All_u^↑`: labels occurring on every directed walk from `u`
to `M.termNode`. -/
def allUp (M : MDD n L K) (u : M.Vertex) : Set L :=
  { l | ∀ q : Quiver.Path u M.termNode, l ∈ M.pathLabels q }

lemma someDown_def (M : MDD n L K) (u : M.Vertex) :
    M.someDown u = { l | ∃ p : Quiver.Path M.rootNode u, l ∈ M.pathLabels p } := rfl

lemma allDown_def (M : MDD n L K) (u : M.Vertex) :
    M.allDown u = { l | ∀ p : Quiver.Path M.rootNode u, l ∈ M.pathLabels p } := rfl

lemma someUp_def (M : MDD n L K) (u : M.Vertex) :
    M.someUp u = { l | ∃ q : Quiver.Path u M.termNode, l ∈ M.pathLabels q } := rfl

lemma allUp_def (M : MDD n L K) (u : M.Vertex) :
    M.allUp u = { l | ∀ q : Quiver.Path u M.termNode, l ∈ M.pathLabels q } := rfl

@[simp, grind =] lemma mem_someDown_iff (M : MDD n L K) {u : M.Vertex} {l : L} :
    l ∈ M.someDown u ↔ ∃ p : Quiver.Path M.rootNode u, l ∈ M.pathLabels p := Iff.rfl

@[simp, grind =] lemma mem_allDown_iff (M : MDD n L K) {u : M.Vertex} {l : L} :
    l ∈ M.allDown u ↔ ∀ p : Quiver.Path M.rootNode u, l ∈ M.pathLabels p := Iff.rfl

@[simp, grind =] lemma mem_someUp_iff (M : MDD n L K) {u : M.Vertex} {l : L} :
    l ∈ M.someUp u ↔ ∃ q : Quiver.Path u M.termNode, l ∈ M.pathLabels q := Iff.rfl

@[simp, grind =] lemma mem_allUp_iff (M : MDD n L K) {u : M.Vertex} {l : L} :
    l ∈ M.allUp u ↔ ∀ q : Quiver.Path u M.termNode, l ∈ M.pathLabels q := Iff.rfl

@[simp, grind =] lemma someDown_rootNode (M : MDD n L K) : M.someDown M.rootNode = ∅ := by
  ext l; simp only [mem_someDown_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro p; rw [M.path_self_eq_nil p, M.pathLabels_nil]; simp

@[simp, grind =] lemma allDown_rootNode (M : MDD n L K) : M.allDown M.rootNode = ∅ := by
  ext l; simp only [mem_allDown_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨Quiver.Path.nil, by simp⟩

@[simp, grind =] lemma someUp_termNode (M : MDD n L K) : M.someUp M.termNode = ∅ := by
  ext l; simp only [mem_someUp_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro q; rw [M.path_self_eq_nil q, M.pathLabels_nil]; simp

@[simp, grind =] lemma allUp_termNode (M : MDD n L K) : M.allUp M.termNode = ∅ := by
  ext l; simp only [mem_allUp_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨Quiver.Path.nil, by simp⟩

/-- Whenever `u` is reachable from `M.rootNode`, `M.allDown u ⊆ M.someDown u`. -/
theorem allDown_subset_someDown (M : MDD n L K) {u : M.Vertex}
    (hreach : Nonempty (Quiver.Path M.rootNode u)) : M.allDown u ⊆ M.someDown u :=
  fun _ hl ↦ let ⟨p⟩ := hreach; ⟨p, hl p⟩

/-- Whenever `M.termNode` is reachable from `u`, `M.allUp u ⊆ M.someUp u`. -/
theorem allUp_subset_someUp (M : MDD n L K) {u : M.Vertex}
    (hreach : Nonempty (Quiver.Path u M.termNode)) : M.allUp u ⊆ M.someUp u :=
  fun _ hl ↦ let ⟨q⟩ := hreach; ⟨q, hl q⟩

/-- Every arrow `e : v ⟶ u` propagates `M.someDown v` into `M.someDown u`. -/
theorem someDown_subset_of_arrow (M : MDD n L K) {v u : M.Vertex} (e : v ⟶ u) :
    M.someDown v ⊆ M.someDown u := fun _ ⟨p, hp⟩ ↦ ⟨p.cons e, by simp [hp]⟩

/-- Every arrow `e : v ⟶ u` from reachable `v` inserts `M.arrowLabel e` into `M.someDown u`. -/
theorem insert_someDown_subset_of_arrow (M : MDD n L K) {v u : M.Vertex} (e : v ⟶ u)
    (hreach : Nonempty (Quiver.Path M.rootNode v)) :
    insert (M.arrowLabel e) (M.someDown v) ⊆ M.someDown u := by
  rintro l (rfl | hl); · rcases hreach with ⟨p⟩; exact ⟨p.cons e, by simp⟩
  · exact M.someDown_subset_of_arrow e hl

/-- One-step top-down propagation of `M.allDown`: along any incoming arrow `e : v ⟶ u`,
`M.allDown u ⊆ insert (M.arrowLabel e) (M.allDown v)`. -/
theorem allDown_subset_insert_of_arrow (M : MDD n L K) {v u : M.Vertex} (e : v ⟶ u) :
    M.allDown u ⊆ insert (M.arrowLabel e) (M.allDown v) := fun l hl ↦ by
  by_cases hle : l = M.arrowLabel e; · exact Or.inl hle
  · refine Or.inr fun p ↦ ?_; have hm := hl (p.cons e)
    rw [M.pathLabels_cons, List.mem_append, List.mem_singleton] at hm
    exact hm.resolve_right hle

/-- Inductive characterization of `M.allDown u` for `u ≠ M.rootNode`. -/
theorem mem_allDown_iff_forall_arrow (M : MDD n L K) {u : M.Vertex} (hne : u ≠ M.rootNode) {l : L} :
    l ∈ M.allDown u ↔ ∀ (v : M.Vertex) (e : v ⟶ u), l ∈ insert (M.arrowLabel e) (M.allDown v) := by
  refine ⟨fun hl v e ↦ M.allDown_subset_insert_of_arrow e hl, fun hall p ↦ ?_⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons p' e => exact (hall _ e).elim (fun h ↦ by simp [h]) (fun hp' ↦ by simp [hp' p'])

/-- Inductive characterization of `M.someDown u` for `u ≠ M.rootNode`. -/
theorem mem_someDown_iff_exists_arrow (M : MDD n L K) {u : M.Vertex} (hne : u ≠ M.rootNode)
    {l : L} : l ∈ M.someDown u ↔ ∃ (v : M.Vertex) (e : v ⟶ u),
      Nonempty (Quiver.Path M.rootNode v) ∧ l ∈ insert (M.arrowLabel e) (M.someDown v) := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨v, e, hreach, hl⟩ ↦ M.insert_someDown_subset_of_arrow e hreach hl⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons p' e =>
    rw [M.pathLabels_cons, List.mem_append, List.mem_singleton] at hp
    exact ⟨_, e, ⟨p'⟩, hp.elim (fun h ↦ Or.inr ⟨p', h⟩) Or.inl⟩

end LabelDomains

/-! ### Sequencing-Exact Nodes, Split Selection, and Exact Cutsets -/

section ExactCutsets
variable {n : ℕ} {L K : Type*}

/-- Sequencing-exact node predicate defined by well-founded recursion on the layer index `u.1.1.1`:
`M.someDown u = M.allDown u` and every immediate predecessor `v` with a root-reachable incoming
arrow (`Nonempty (v ⟶ u)` and `Nonempty (Quiver.Path M.rootNode v)`) is also sequencing-exact. -/
def IsSeqExactNode (M : MDD n L K) (u : M.Vertex) : Prop :=
  M.someDown u = M.allDown u ∧
    ∀ (v : M.Vertex), Nonempty (v ⟶ u) → Nonempty (Quiver.Path M.rootNode v) → M.IsSeqExactNode v
termination_by u.1.1.1
decreasing_by rename_i he _; rcases he with ⟨e⟩; exact M.arrow_layer_lt e

/-- One-step unfolding characterization of `MDD.IsSeqExactNode`. -/
theorem isSeqExactNode_iff (M : MDD n L K) (u : M.Vertex) :
    M.IsSeqExactNode u ↔ M.someDown u = M.allDown u ∧
      ∀ (v : M.Vertex) (_ : v ⟶ u), Nonempty (Quiver.Path M.rootNode v) → M.IsSeqExactNode v := by
  rw [IsSeqExactNode]
  exact and_congr_right' (forall_congr' fun _ ↦ ⟨fun h e ↦ h ⟨e⟩, fun h ⟨e⟩ ↦ h e⟩)

/-- `M.rootNode` is unconditionally sequencing-exact. -/
@[simp] theorem isSeqExactNode_rootNode (M : MDD n L K) : M.IsSeqExactNode M.rootNode := by
  rw [isSeqExactNode_iff]
  refine ⟨by rw [M.someDown_rootNode, M.allDown_rootNode], fun v e ⟨p⟩ ↦ ?_⟩
  exfalso; have h1 := M.path_length_add_layer p; have h2 := M.arrow_layer_lt e; omega

/-- Every arrow `e : v ⟶ u` from a root-reachable predecessor `v` into a sequencing-exact node `u`
has sequencing-exact source `v`. -/
theorem IsSeqExactNode.of_arrow {M : MDD n L K} {v u : M.Vertex} (hu : M.IsSeqExactNode u)
    (e : v ⟶ u) (hv : Nonempty (Quiver.Path M.rootNode v)) : M.IsSeqExactNode v :=
  ((M.isSeqExactNode_iff u).mp hu).2 v e hv

/-- Every root-reachable ancestor `w` along a walk `q : Quiver.Path w u` ending at a
sequencing-exact node `u` is also sequencing-exact. -/
theorem IsSeqExactNode.of_path {M : MDD n L K} {w u : M.Vertex} (hu : M.IsSeqExactNode u)
    (q : Quiver.Path w u) (hw : Nonempty (Quiver.Path M.rootNode w)) : M.IsSeqExactNode w := by
  induction q with
  | nil => exact hu
  | cons q' e ih => rcases hw with ⟨p₀⟩; exact ih (hu.of_arrow e ⟨p₀.comp q'⟩)

/-- Ancestor characterization of `MDD.IsSeqExactNode`: `u` is sequencing-exact iff
`M.someDown u = M.allDown u` and every root-reachable ancestor `w` of `u` satisfies
`M.someDown w = M.allDown w`. -/
theorem isSeqExactNode_iff_forall_ancestors (M : MDD n L K) (u : M.Vertex) :
    M.IsSeqExactNode u ↔ M.someDown u = M.allDown u ∧
      ∀ (w : M.Vertex), Nonempty (Quiver.Path M.rootNode w) → Nonempty (Quiver.Path w u) →
        M.someDown w = M.allDown w := by
  refine ⟨fun hu ↦ ⟨((M.isSeqExactNode_iff u).mp hu).1,
    fun w hw ⟨q⟩ ↦ ((M.isSeqExactNode_iff w).mp (hu.of_path q hw)).1⟩, ?_⟩
  induction hk : u.1.1.1 using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rintro ⟨hequ, hall⟩; rw [M.isSeqExactNode_iff]
    exact ⟨hequ, fun v e hv ↦ ih v.1.1.1 (hk ▸ M.arrow_layer_lt e) v rfl
      ⟨hall v hv ⟨Quiver.Path.nil.cons e⟩, fun w hw ⟨q⟩ ↦ hall w hw ⟨q.cons e⟩⟩⟩

/-- At a sequencing-exact node `u`, every walk `p : Quiver.Path M.rootNode u` carries the exact
label set `M.allDown u`. -/
theorem IsSeqExactNode.pathLabels_set_eq_allDown {M : MDD n L K} {u : M.Vertex}
    (hu : M.IsSeqExactNode u) (p : Quiver.Path M.rootNode u) :
    { l | l ∈ M.pathLabels p } = M.allDown u := by
  have heq : M.someDown u = M.allDown u := ((M.isSeqExactNode_iff u).mp hu).1
  ext l; exact ⟨fun hl ↦ heq ▸ ⟨p, hl⟩, fun hl ↦ hl p⟩

/-- At a sequencing-exact node `u`, any two root-to-`u` walks carry identical label sets. -/
theorem IsSeqExactNode.pathLabels_set_eq {M : MDD n L K} {u : M.Vertex}
    (hu : M.IsSeqExactNode u) (p₁ p₂ : Quiver.Path M.rootNode u) :
    { l | l ∈ M.pathLabels p₁ } = { l | l ∈ M.pathLabels p₂ } := by
  rw [hu.pathLabels_set_eq_allDown p₁, hu.pathLabels_set_eq_allDown p₂]

/-- Candidate nodes on layer `j` eligible for splitting with respect to label `φ`:
registered layer-`j` nodes where `φ ∈ M.someDown u \ M.allDown u`. -/
def selectSplitNodes (M : MDD n L K) (j : Fin (n + 1)) (φ : L) : Set M.Vertex :=
  { u : M.Vertex | u.1.1 = j ∧ u.1.2 ∈ M.nodes j ∧ φ ∈ M.someDown u \ M.allDown u }

lemma selectSplitNodes_def (M : MDD n L K) (j : Fin (n + 1)) (φ : L) :
    M.selectSplitNodes j φ =
      { u : M.Vertex | u.1.1 = j ∧ u.1.2 ∈ M.nodes j ∧ φ ∈ M.someDown u \ M.allDown u } := rfl

@[simp, grind =] lemma mem_selectSplitNodes_iff (M : MDD n L K) {j : Fin (n + 1)} {φ : L}
    {u : M.Vertex} : u ∈ M.selectSplitNodes j φ ↔
      u.1.1 = j ∧ u.1.2 ∈ M.nodes j ∧ φ ∈ M.someDown u \ M.allDown u := Iff.rfl

/-- Every node selected for splitting on any label `φ` is not sequencing-exact. -/
theorem not_isSeqExactNode_of_mem_selectSplitNodes {M : MDD n L K} {j : Fin (n + 1)} {φ : L}
    {u : M.Vertex} (hu : u ∈ M.selectSplitNodes j φ) : ¬ M.IsSeqExactNode u := fun hex ↦
  hu.2.2.2 (((M.isSeqExactNode_iff u).mp hex).1 ▸ hu.2.2.1)

/-- Whenever a reachable node `u` has `M.someDown u ≠ M.allDown u`, there exists a witness label
`φ ∈ M.someDown u \ M.allDown u`. -/
theorem exists_mem_someDown_diff_allDown {M : MDD n L K} {u : M.Vertex}
    (hreach : Nonempty (Quiver.Path M.rootNode u)) (hne : M.someDown u ≠ M.allDown u) :
    ∃ φ : L, φ ∈ M.someDown u \ M.allDown u := by
  by_contra hno
  refine hne (Set.Subset.antisymm (fun φ hsome ↦ ?_) (M.allDown_subset_someDown hreach))
  by_contra hnotall; exact hno ⟨φ, hsome, hnotall⟩

/-- A vertex set `S : Set M.Vertex` is a *cutset* of `M` if every root-to-terminal walk decomposes
through at least one vertex `u ∈ S`. -/
def IsCutset (M : MDD n L K) (S : Set M.Vertex) : Prop :=
  ∀ p : Quiver.Path M.rootNode M.termNode,
    ∃ u ∈ S, ∃ (p₁ : Quiver.Path M.rootNode u) (p₂ : Quiver.Path u M.termNode), p = p₁.comp p₂

lemma isCutset_def (M : MDD n L K) (S : Set M.Vertex) :
    M.IsCutset S = ∀ p : Quiver.Path M.rootNode M.termNode,
      ∃ u ∈ S, ∃ (p₁ : Quiver.Path M.rootNode u) (p₂ : Quiver.Path u M.termNode),
        p = p₁.comp p₂ := rfl

@[simp, grind =] lemma isCutset_iff (M : MDD n L K) {S : Set M.Vertex} :
    M.IsCutset S ↔ ∀ p : Quiver.Path M.rootNode M.termNode,
      ∃ u ∈ S, ∃ (p₁ : Quiver.Path M.rootNode u) (p₂ : Quiver.Path u M.termNode),
        p = p₁.comp p₂ := Iff.rfl

/-- An *exact cutset* of `M` is a cutset `S` whose every node is sequencing-exact. -/
def IsExactCutset (M : MDD n L K) (S : Set M.Vertex) : Prop :=
  M.IsCutset S ∧ ∀ u ∈ S, M.IsSeqExactNode u

lemma isExactCutset_def (M : MDD n L K) (S : Set M.Vertex) :
    M.IsExactCutset S = (M.IsCutset S ∧ ∀ u ∈ S, M.IsSeqExactNode u) := rfl

@[simp, grind =] lemma isExactCutset_iff (M : MDD n L K) {S : Set M.Vertex} :
    M.IsExactCutset S ↔ M.IsCutset S ∧ ∀ u ∈ S, M.IsSeqExactNode u := Iff.rfl

/-- `{M.rootNode}` is always a cutset of `M`. -/
theorem isCutset_singleton_rootNode (M : MDD n L K) : M.IsCutset {M.rootNode} :=
  fun p ↦ ⟨M.rootNode, Set.mem_singleton _, Quiver.Path.nil, p, (Quiver.Path.nil_comp p).symm⟩

/-- `{M.rootNode}` is always an exact cutset of `M`. -/
theorem isExactCutset_singleton_rootNode (M : MDD n L K) : M.IsExactCutset {M.rootNode} :=
  ⟨M.isCutset_singleton_rootNode, fun _ hu ↦
    Set.mem_singleton_iff.mp hu ▸ M.isSeqExactNode_rootNode⟩

/-- **Cutset solution decomposition**: for any cutset `S`, `M.Sol` equals the union over `u ∈ S`
of concatenations of root-to-`u` label sequences with `u`-to-terminal label sequences. -/
theorem IsCutset.sol_eq_biUnion {M : MDD n L K} {S : Set M.Vertex} (hS : M.IsCutset S) :
    M.Sol = ⋃ u ∈ S, { zs : List L | ∃ xs ys : List L,
      (∃ p₁ : Quiver.Path M.rootNode u, M.pathLabels p₁ = xs) ∧
      (∃ p₂ : Quiver.Path u M.termNode, M.pathLabels p₂ = ys) ∧ xs ++ ys = zs } := by
  ext zs; simp only [M.mem_sol_iff, Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · rintro ⟨p, rfl⟩; obtain ⟨u, huS, p₁, p₂, rfl⟩ := hS p
    exact ⟨u, huS, M.pathLabels p₁, M.pathLabels p₂, ⟨p₁, rfl⟩, ⟨p₂, rfl⟩,
      (M.pathLabels_comp p₁ p₂).symm⟩
  · rintro ⟨u, -, xs, ys, ⟨p₁, rfl⟩, ⟨p₂, rfl⟩, rfl⟩
    exact ⟨p₁.comp p₂, M.pathLabels_comp p₁ p₂⟩

/-- **Cutset shortest-path decomposition**: for any finite cutset `S : Finset M.Vertex`,
`M.shortestValue` equals the infimum over `u ∈ S` of `M.shortestDist u` plus the `u`-to-terminal
shortest-path distance. -/
theorem IsCutset.shortestValue_eq_inf [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {M : MDD n L K} {S : Finset M.Vertex} (hS : M.IsCutset (S : Set M.Vertex)) :
    M.shortestValue =
      S.inf fun u ↦ M.shortestDist u + Quiver.shortestPathDist M.arcWeight u M.termNode := by
  refine le_antisymm (Finset.le_inf_iff.mpr fun u _ ↦ ?_) ?_
  · by_cases h1 : Nonempty (Quiver.Path M.rootNode u)
    · by_cases h2 : Nonempty (Quiver.Path u M.termNode)
      · obtain ⟨p₁, -, -, hp₁⟩ :=
          M.isConservativeWeight.exists_lt_card_addWeight_eq_shortestPathDist h1
        obtain ⟨p₂, -, -, hp₂⟩ :=
          M.isConservativeWeight.exists_lt_card_addWeight_eq_shortestPathDist h2
        rw [M.shortestDist_def, ← hp₁, ← hp₂, ← WithTop.coe_add, ← Quiver.Path.addWeight_comp]
        exact M.shortestValue_le_pathWeight (p₁.comp p₂)
      · rw [M.isConservativeWeight.shortestPathDist_eq_top_iff.mpr (not_nonempty_iff.mp h2),
          WithTop.add_top]; exact le_top
    · rw [M.shortestDist_eq_top_iff.mpr (not_nonempty_iff.mp h1), WithTop.top_add]; exact le_top
  · rw [M.shortestValue_def, M.shortestDist_def]
    refine M.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨u, huS, p₁, p₂, rfl⟩ := hS p
    refine (Finset.inf_le huS).trans ?_
    rw [Quiver.Path.addWeight_comp, WithTop.coe_add, M.shortestDist_def]
    exact add_le_add (M.isConservativeWeight.shortestPathDist_le_addWeight p₁)
      (M.isConservativeWeight.shortestPathDist_le_addWeight p₂)

end ExactCutsets

/-! ### Node Splitting and Exact Path/Weight Invariance -/

section NodeSplitting
variable {n : ℕ} {L K : Type*}

/-- First fresh node identifier on layer `j` strictly exceeding all existing identifiers in
`M.nodes j`. -/
def freshId1 (M : MDD n L K) (j : Fin (n + 1)) : ℕ := (M.nodes j).sup id + 1

/-- Second fresh node identifier on layer `j`, distinct from `freshId1` and outside `M.nodes j`. -/
def freshId2 (M : MDD n L K) (j : Fin (n + 1)) : ℕ := (M.nodes j).sup id + 2

lemma freshId1_def (M : MDD n L K) (j : Fin (n + 1)) : M.freshId1 j = (M.nodes j).sup id + 1 := rfl

lemma freshId2_def (M : MDD n L K) (j : Fin (n + 1)) : M.freshId2 j = (M.nodes j).sup id + 2 := rfl

lemma freshId1_notMem (M : MDD n L K) (j : Fin (n + 1)) : M.freshId1 j ∉ M.nodes j := fun hmem ↦ by
  have hle : M.freshId1 j ≤ (M.nodes j).sup id := Finset.le_sup (f := id) hmem
  rw [freshId1_def] at hle; omega

lemma freshId2_notMem (M : MDD n L K) (j : Fin (n + 1)) : M.freshId2 j ∉ M.nodes j := fun hmem ↦ by
  have hle : M.freshId2 j ≤ (M.nodes j).sup id := Finset.le_sup (f := id) hmem
  rw [freshId2_def] at hle; omega

lemma freshId1_ne_freshId2 (M : MDD n L K) (j : Fin (n + 1)) : M.freshId1 j ≠ M.freshId2 j := by
  rw [freshId1_def, freshId2_def]; omega

/-- Split node `u` on layer `k : Fin (n + 1)` into two fresh node identifiers `u₁` and `u₂`
according to the incoming-arc predicate `pred : MDArc L K → Bool`. Incoming arcs targeting `u` at
step `k - 1` are redirected to `u₁` when `pred a = true` and to `u₂` otherwise; outgoing arcs
leaving `u` at step `k` are duplicated from both `u₁` and `u₂`. -/
noncomputable def splitNode (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) : MDD n L K where
  rootLayer := M.rootLayer
  termLayer := M.termLayer
  root := M.root
  terminal := M.terminal
  nodes i := by classical exact if i = k then (M.nodes k \ {u}) ∪ {u₁, u₂} else M.nodes i
  arcs i := by
    classical exact
      if i.1 + 1 = k.1 then (M.arcs i).image fun a ↦
        if a.dst = u then { a with dst := if pred a then u₁ else u₂ } else a
      else if i.1 = k.1 then ((M.arcs i).filter fun b ↦ b.src ≠ u) ∪
        (((M.arcs i).filter fun b ↦ b.src = u).image fun b ↦ { b with src := u₁ }) ∪
        (((M.arcs i).filter fun b ↦ b.src = u).image fun b ↦ { b with src := u₂ })
      else M.arcs i

@[simp] lemma splitNode_rootLayer (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).rootLayer = M.rootLayer := rfl

@[simp] lemma splitNode_termLayer (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).termLayer = M.termLayer := rfl

@[simp] lemma splitNode_root (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).root = M.root := rfl

@[simp] lemma splitNode_terminal (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).terminal = M.terminal := rfl

lemma splitNode_nodes_eq_self (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) {i : Fin (n + 1)} (hi : i ≠ k) :
    (M.splitNode k u u₁ u₂ pred).nodes i = M.nodes i := by classical simp [splitNode, hi]

lemma splitNode_nodes_target (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) :
    (M.splitNode k u u₁ u₂ pred).nodes k = (M.nodes k \ {u}) ∪ {u₁, u₂} := by
  classical simp [splitNode]

lemma splitNode_arcs_in (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) {i : Fin n} (hin : i.1 + 1 = k.1) :
    (M.splitNode k u u₁ u₂ pred).arcs i = (by
      classical exact (M.arcs i).image fun a ↦
        if a.dst = u then { a with dst := if pred a then u₁ else u₂ } else a) := by
  classical simp [splitNode, hin]

lemma splitNode_arcs_out (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) {i : Fin n} (hout : i.1 = k.1) :
    (M.splitNode k u u₁ u₂ pred).arcs i = (by
      classical exact ((M.arcs i).filter fun b ↦ b.src ≠ u) ∪
        (((M.arcs i).filter fun b ↦ b.src = u).image fun b ↦ { b with src := u₁ }) ∪
        (((M.arcs i).filter fun b ↦ b.src = u).image fun b ↦ { b with src := u₂ })) := by
  classical have hin : i.1 + 1 ≠ k.1 := by omega
  simp [splitNode, hout]

lemma splitNode_arcs_other (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) {i : Fin n} (hin : i.1 + 1 ≠ k.1) (hout : i.1 ≠ k.1) :
    (M.splitNode k u u₁ u₂ pred).arcs i = M.arcs i := by classical simp [splitNode, hin, hout]

/-- Splitting `u ∈ M.nodes k` into distinct fresh identifiers `u₁, u₂ ∉ M.nodes k` increases layer
width at `k` by `1`. -/
theorem splitNode_layerWidth_target (M : MDD n L K) (k : Fin (n + 1)) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k) (hne : u₁ ≠ u₂)
    (pred : MDArc L K → Bool) :
    (M.splitNode k u u₁ u₂ pred).layerWidth k = M.layerWidth k + 1 := by
  rw [layerWidth_def, layerWidth_def, splitNode_nodes_target]
  have hdisj : Disjoint (M.nodes k \ {u}) {u₁, u₂} := Finset.disjoint_right.mpr fun x hx hmem ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu₁ (Finset.mem_sdiff.mp hmem).1
    · exact hu₂ ((Finset.mem_singleton.mp hx') ▸ (Finset.mem_sdiff.mp hmem).1)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu),
    Finset.card_singleton, Finset.card_pair hne]
  have hpos : 1 ≤ (M.nodes k).card := Finset.card_pos.mpr ⟨u, hu⟩; omega

/-- Splitting layer `k` leaves the width of every other layer `i ≠ k` unchanged. -/
theorem splitNode_layerWidth_of_ne (M : MDD n L K) (k : Fin (n + 1)) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) {i : Fin (n + 1)} (hi : i ≠ k) :
    (M.splitNode k u u₁ u₂ pred).layerWidth i = M.layerWidth i := by
  rw [layerWidth_def, layerWidth_def, splitNode_nodes_eq_self _ _ _ _ _ _ hi]

private lemma castSucc_ne_of_add_one_eq {i : Fin n} {k : Fin (n + 1)} (h : i.1 + 1 = k.1) :
    i.castSucc ≠ k := fun heq ↦ by
  have hval : i.1 = k.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val heq
  omega

private lemma succ_ne_of_val_eq {i : Fin n} {k : Fin (n + 1)} (h : i.1 = k.1) :
    i.succ ≠ k := fun heq ↦ by
  have hval : i.1 + 1 = k.1 := by simpa [Fin.val_succ] using congrArg Fin.val heq
  omega

/-- Splitting an internal node on `M.rootLayer < k < M.termLayer` preserves `IsWellFormed`. -/
theorem splitNode_isWellFormed {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) (u u₁ u₂ : ℕ)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).IsWellFormed := by
  classical
  rw [isWellFormed_iff]; refine ⟨hwf.rootLayer_le, ?_, ?_, ?_, ?_⟩
  · rw [splitNode_rootLayer, splitNode_root, splitNode_nodes_eq_self _ _ _ _ _ _ hroot.ne, hwf.2.1]
  · rw [splitNode_termLayer, splitNode_terminal,
      splitNode_nodes_eq_self _ _ _ _ _ _ hterm.ne', hwf.2.2.1]
  · intro i hi
    have hik : i ≠ k := fun h ↦ by subst h; exact hi.elim (lt_asymm · hroot) (lt_asymm · hterm)
    rw [splitNode_nodes_eq_self _ _ _ _ _ _ hik]; exact hwf.2.2.2.1 i hi
  · intro i a ha
    by_cases hin : i.1 + 1 = k.1
    · have hisucc : i.succ = k := Fin.ext hin
      rw [splitNode_arcs_in _ _ _ _ _ _ hin] at ha; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [splitNode_nodes_eq_self _ _ _ _ _ _ (castSucc_ne_of_add_one_eq hin),
        hisucc, splitNode_nodes_target]
      have hbs : b.src ∈ M.nodes i.castSucc := hwf.src_mem hb
      have hbd : b.dst ∈ M.nodes k := hisucc ▸ hwf.dst_mem hb
      split_ifs with hdu hp
      · exact ⟨hbs, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
      · exact ⟨hbs, Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      · exact ⟨hbs, Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hbd, Finset.notMem_singleton.mpr hdu⟩)⟩
    · by_cases hout : i.1 = k.1
      · have hicast : i.castSucc = k := Fin.ext hout
        rw [splitNode_arcs_out _ _ _ _ _ _ hout] at ha
        rw [hicast, splitNode_nodes_target,
          splitNode_nodes_eq_self _ _ _ _ _ _ (succ_ne_of_val_eq hout)]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at ha
        rcases ha with (⟨hb, hne⟩ | ⟨b, ⟨hb, -⟩, rfl⟩) | ⟨b, ⟨hb, -⟩, rfl⟩
        · exact ⟨Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hicast ▸ hwf.src_mem hb, Finset.notMem_singleton.mpr hne⟩),
            hwf.dst_mem hb⟩
        · have hbd : b.dst ∈ M.nodes i.succ := hwf.dst_mem hb
          exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), hbd⟩
        · have hbd : b.dst ∈ M.nodes i.succ := hwf.dst_mem hb
          exact ⟨Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hbd⟩
      · have hicast : i.castSucc ≠ k := fun h ↦
          hout (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
        have hisucc : i.succ ≠ k := fun h ↦
          hin (by simpa [Fin.val_succ] using congrArg Fin.val h)
        rw [splitNode_arcs_other _ _ _ _ _ _ hin hout] at ha
        rw [splitNode_nodes_eq_self _ _ _ _ _ _ hicast, splitNode_nodes_eq_self _ _ _ _ _ _ hisucc]
        exact ⟨hwf.src_mem ha, hwf.dst_mem ha⟩

/-- Splitting an internal node on `0 < k.1 < n` preserves `IsFull`. -/
theorem splitNode_isFull {M : MDD n L K} (hFull : M.IsFull) (k : Fin (n + 1)) (hk0 : 0 < k.1)
    (hkn : k.1 < n) (u u₁ u₂ : ℕ) (pred : MDArc L K → Bool) :
    (M.splitNode k u u₁ u₂ pred).IsFull := by
  have hroot : M.rootLayer < k := by change M.rootLayer.1 < k.1; rw [hFull.rootLayer_eq]; exact hk0
  have hterm : k < M.termLayer := by change k.1 < M.termLayer.1; rw [hFull.termLayer_eq]; exact hkn
  exact ⟨splitNode_isWellFormed hFull.isWellFormed k hroot hterm u u₁ u₂ pred,
    hFull.rootLayer_eq, hFull.termLayer_eq⟩

/-! #### Projection and Lifting Between `splitNode` and `M` -/

private def splitProjPair (k : Fin (n + 1)) (u u₁ u₂ : ℕ) (x : Fin (n + 1) × ℕ) :
    Fin (n + 1) × ℕ := if x.1 = k ∧ (x.2 = u₁ ∨ x.2 = u₂) then (k, u) else x

private lemma splitProjPair_of_fst_ne (k : Fin (n + 1)) (u u₁ u₂ : ℕ) {x : Fin (n + 1) × ℕ}
    (hx : x.1 ≠ k) : splitProjPair k u u₁ u₂ x = x := by simp [splitProjPair, hx]

private lemma splitProjPair_of_snd_ne (k : Fin (n + 1)) (u u₁ u₂ : ℕ) {x : Fin (n + 1) × ℕ}
    (h1 : x.2 ≠ u₁) (h2 : x.2 ≠ u₂) : splitProjPair k u u₁ u₂ x = x := by
  simp [splitProjPair, h1, h2]

private lemma splitProjPair_mem_vertexFinset {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (pred : MDArc L K → Bool)
    (v : (M.splitNode k u u₁ u₂ pred).Vertex) :
    splitProjPair k u u₁ u₂ v.1 ∈ M.vertexFinset := by
  classical
  have hwf' := splitNode_isWellFormed hwf k hroot hterm u u₁ u₂ pred
  rcases v with ⟨vp, hvp⟩
  by_cases hhit : vp.1 = k ∧ (vp.2 = u₁ ∨ vp.2 = u₂)
  · simp only [splitProjPair, hhit, and_self, ↓reduceIte]; exact M.mem_vertexFinset_of_mem_nodes hu
  · simp only [splitProjPair, hhit, ↓reduceIte]
    have hlayer : ∀ (i : Fin (n + 1)) (x : ℕ),
        x ∈ (M.splitNode k u u₁ u₂ pred).nodes i → (i, x) = vp → vp ∈ M.vertexFinset := by
      intro i x hx hix; rw [← hix]; by_cases hik : i = k
      · subst hik; rw [splitNode_nodes_target] at hx
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with ⟨hxm, -⟩ | rfl | rfl
        · exact M.mem_vertexFinset_of_mem_nodes hxm
        · exact absurd ⟨(congrArg Prod.fst hix).symm, Or.inl (congrArg Prod.snd hix).symm⟩ hhit
        · exact absurd ⟨(congrArg Prod.fst hix).symm, Or.inr (congrArg Prod.snd hix).symm⟩ hhit
      · rw [splitNode_nodes_eq_self _ _ _ _ _ _ hik] at hx
        exact M.mem_vertexFinset_of_mem_nodes hx
    rw [(M.splitNode k u u₁ u₂ pred).vertexFinset_def] at hvp
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and] at hvp
    rcases hvp with hvp | hvp | ⟨i, x, hx, hix⟩ | ⟨i, ⟨a, ha, hia⟩ | ⟨a, ha, hia⟩⟩
    · rw [hvp]; exact M.root_mem_vertexFinset
    · rw [hvp]; exact M.terminal_mem_vertexFinset
    · exact hlayer i x hx hix
    · exact hlayer i.castSucc a.src (hwf'.src_mem ha) hia
    · exact hlayer i.succ a.dst (hwf'.dst_mem ha) hia

private def splitProjVertex {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k)
    (pred : MDArc L K → Bool) (v : (M.splitNode k u u₁ u₂ pred).Vertex) : M.Vertex :=
  ⟨splitProjPair k u u₁ u₂ v.1, splitProjPair_mem_vertexFinset hwf k hroot hterm hu pred v⟩

private lemma splitProjVertex_rootNode {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k)
    (pred : MDArc L K → Bool) :
    splitProjVertex hwf k hroot hterm hu pred (M.splitNode k u u₁ u₂ pred).rootNode =
      M.rootNode := Subtype.ext (by simp [splitProjVertex, splitProjPair, hroot.ne])

private lemma splitProjVertex_termNode {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k)
    (pred : MDArc L K → Bool) :
    splitProjVertex hwf k hroot hterm hu pred (M.splitNode k u u₁ u₂ pred).termNode =
      M.termNode := Subtype.ext (by simp [splitProjVertex, splitProjPair, hterm.ne'])

private lemma splitProj_arrow {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k)
    (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k) (pred : MDArc L K → Bool)
    {v w : (M.splitNode k u u₁ u₂ pred).Vertex} (e : v ⟶ w) :
    ∃ e' : splitProjVertex hwf k hroot hterm hu pred v ⟶
        splitProjVertex hwf k hroot hterm hu pred w,
      M.arrowLabel e' = (M.splitNode k u u₁ u₂ pred).arrowLabel e ∧
      M.arcWeight e' = (M.splitNode k u u₁ u₂ pred).arcWeight e := by
  classical
  let M' := M.splitNode k u u₁ u₂ pred; let i := M'.arrowStep e; let a := M'.arrowArc e
  have ha : a ∈ M'.arcs i := M'.arrowArc_mem e
  have hsrc : (i.castSucc, a.src) = v.1 := M'.arrow_castSucc_src e
  have hdst : (i.succ, a.dst) = w.1 := M'.arrow_succ_dst e
  by_cases hin : i.1 + 1 = k.1
  · have hisucc : i.succ = k := Fin.ext hin
    rw [splitNode_arcs_in _ _ _ _ _ _ hin] at ha; obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
    have hsrc_eq : b.src = a.src := by rw [← hba]; split_ifs <;> rfl
    have hproj_v : (i.castSucc, b.src) = (splitProjVertex hwf k hroot hterm hu pred v).1 := by
      change (i.castSucc, b.src) = splitProjPair k u u₁ u₂ v.1
      rw [splitProjPair_of_fst_ne _ _ _ _
        ((congrArg Prod.fst hsrc).symm.trans_ne (castSucc_ne_of_add_one_eq hin)), ← hsrc, hsrc_eq]
    have hproj_w : (i.succ, b.dst) = (splitProjVertex hwf k hroot hterm hu pred w).1 := by
      change (i.succ, b.dst) = splitProjPair k u u₁ u₂ w.1
      have hw1 : w.1.1 = k := (congrArg Prod.fst hdst).symm.trans hisucc
      have hw2 : w.1.2 = a.dst := (congrArg Prod.snd hdst).symm
      by_cases hbu : b.dst = u
      · have hadst : a.dst = if pred b then u₁ else u₂ := by rw [← hba]; simp [hbu]
        have hor : w.1.2 = u₁ ∨ w.1.2 = u₂ := by rw [hw2, hadst]; split_ifs <;> simp
        simp [splitProjPair, hw1, hor, hisucc, hbu]
      · have hadst : a.dst = b.dst := by rw [← hba]; simp [hbu]
        have hbdst_mem : b.dst ∈ M.nodes k := hisucc ▸ hwf.dst_mem hb
        rw [splitProjPair_of_snd_ne _ _ _ _
          (by rw [hw2, hadst]; exact fun h ↦ hu₁ (h ▸ hbdst_mem))
          (by rw [hw2, hadst]; exact fun h ↦ hu₂ (h ▸ hbdst_mem)), ← hdst, hadst]
    refine ⟨Arrow.mk' i b hb hproj_v hproj_w, ?_, ?_⟩
    · change b.label = a.label; rw [← hba]; split_ifs <;> rfl
    · change b.val = a.val; rw [← hba]; split_ifs <;> rfl
  · by_cases hout : i.1 = k.1
    · have hicast : i.castSucc = k := Fin.ext hout
      rw [splitNode_arcs_out _ _ _ _ _ _ hout] at ha
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at ha
      have hproj_w_base : splitProjPair k u u₁ u₂ w.1 = (i.succ, a.dst) := by
        rw [splitProjPair_of_fst_ne _ _ _ _
          ((congrArg Prod.fst hdst).symm.trans_ne (succ_ne_of_val_eq hout)), ← hdst]
      have hv1 : v.1.1 = k := (congrArg Prod.fst hsrc).symm.trans hicast
      have hv2 : v.1.2 = a.src := (congrArg Prod.snd hsrc).symm
      rcases ha with (⟨haM, -⟩ | ⟨b, ⟨hbM, hbu⟩, hba⟩) | ⟨b, ⟨hbM, hbu⟩, hba⟩
      · have hasrc_mem : a.src ∈ M.nodes k := hicast ▸ hwf.src_mem haM
        have hproj_v : (i.castSucc, a.src) = (splitProjVertex hwf k hroot hterm hu pred v).1 := by
          change (i.castSucc, a.src) = splitProjPair k u u₁ u₂ v.1
          rw [splitProjPair_of_snd_ne _ _ _ _ (by rw [hv2]; exact fun h ↦ hu₁ (h ▸ hasrc_mem))
            (by rw [hv2]; exact fun h ↦ hu₂ (h ▸ hasrc_mem)), ← hsrc]
        exact ⟨Arrow.mk' i a haM hproj_v hproj_w_base.symm, rfl, rfl⟩
      · have hasrc : a.src = u₁ := by rw [← hba]
        have hadst : a.dst = b.dst := by rw [← hba]
        have hproj_v : (i.castSucc, b.src) = (splitProjVertex hwf k hroot hterm hu pred v).1 := by
          change (i.castSucc, b.src) = splitProjPair k u u₁ u₂ v.1
          simp [splitProjPair, hv1, hv2, hasrc, hicast, hbu]
        exact ⟨Arrow.mk' i b hbM hproj_v (hadst ▸ hproj_w_base.symm),
          by change b.label = a.label; rw [← hba], by change b.val = a.val; rw [← hba]⟩
      · have hasrc : a.src = u₂ := by rw [← hba]
        have hadst : a.dst = b.dst := by rw [← hba]
        have hproj_v : (i.castSucc, b.src) = (splitProjVertex hwf k hroot hterm hu pred v).1 := by
          change (i.castSucc, b.src) = splitProjPair k u u₁ u₂ v.1
          simp [splitProjPair, hv1, hv2, hasrc, hicast, hbu]
        exact ⟨Arrow.mk' i b hbM hproj_v (hadst ▸ hproj_w_base.symm),
          by change b.label = a.label; rw [← hba], by change b.val = a.val; rw [← hba]⟩
    · have hicast : i.castSucc ≠ k := fun h ↦
        hout (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
      have hisucc : i.succ ≠ k := fun h ↦
        hin (by simpa [Fin.val_succ] using congrArg Fin.val h)
      rw [splitNode_arcs_other _ _ _ _ _ _ hin hout] at ha
      have hproj_v : (i.castSucc, a.src) = (splitProjVertex hwf k hroot hterm hu pred v).1 := by
        change (i.castSucc, a.src) = splitProjPair k u u₁ u₂ v.1
        rw [splitProjPair_of_fst_ne _ _ _ _ ((congrArg Prod.fst hsrc).symm.trans_ne hicast), ← hsrc]
      have hproj_w : (i.succ, a.dst) = (splitProjVertex hwf k hroot hterm hu pred w).1 := by
        change (i.succ, a.dst) = splitProjPair k u u₁ u₂ w.1
        rw [splitProjPair_of_fst_ne _ _ _ _ ((congrArg Prod.fst hdst).symm.trans_ne hisucc), ← hdst]
      exact ⟨Arrow.mk' i a ha hproj_v hproj_w, rfl, rfl⟩

private lemma splitProj_path [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) {v w : (M.splitNode k u u₁ u₂ pred).Vertex} (p : Quiver.Path v w) :
    ∃ p' : Quiver.Path (splitProjVertex hwf k hroot hterm hu pred v)
        (splitProjVertex hwf k hroot hterm hu pred w),
      M.pathLabels p' = (M.splitNode k u u₁ u₂ pred).pathLabels p ∧
      p'.addWeight M.arcWeight = p.addWeight (M.splitNode k u u₁ u₂ pred).arcWeight := by
  induction p with
  | nil => exact ⟨Quiver.Path.nil, by simp, by simp⟩
  | cons p₀ e ih =>
    obtain ⟨p₀', hlbl, hwt⟩ := ih
    obtain ⟨e', helbl, hewt⟩ := splitProj_arrow hwf k hroot hterm hu hu₁ hu₂ pred e
    refine ⟨p₀'.cons e', by simp [hlbl, helbl], ?_⟩
    rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt, hewt]

private lemma splitLift_step_nonTarget [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (pred : MDArc L K → Bool)
    {v w : M.Vertex} {p₀ : Quiver.Path M.rootNode v} (e : v ⟶ w)
    {v' : (M.splitNode k u u₁ u₂ pred).Vertex}
    (p₀' : Quiver.Path (M.splitNode k u u₁ u₂ pred).rootNode v')
    (hlbl : (M.splitNode k u u₁ u₂ pred).pathLabels p₀' = M.pathLabels p₀)
    (hwt : p₀'.addWeight (M.splitNode k u u₁ u₂ pred).arcWeight = p₀.addWeight M.arcWeight)
    {a' : MDArc L K} (ha' : a' ∈ (M.splitNode k u u₁ u₂ pred).arcs (M.arrowStep e))
    (hisucc : (M.arrowStep e).succ ≠ k) (hsrc' : ((M.arrowStep e).castSucc, a'.src) = v'.1)
    (hdst' : a'.dst = (M.arrowArc e).dst) (hlbl' : a'.label = (M.arrowArc e).label)
    (hval' : a'.val = (M.arrowArc e).val) :
    ∃ (w' : (M.splitNode k u u₁ u₂ pred).Vertex)
      (p' : Quiver.Path (M.splitNode k u u₁ u₂ pred).rootNode w'),
      splitProjVertex hwf k hroot hterm hu pred w' = w ∧
      (w'.1.1 = k → w'.1.2 ≠ u) ∧ (w.1.1 ≠ k → w'.1 = w.1) ∧
      (M.splitNode k u u₁ u₂ pred).pathLabels p' = M.pathLabels (p₀.cons e) ∧
      p'.addWeight (M.splitNode k u u₁ u₂ pred).arcWeight =
        (p₀.cons e).addWeight M.arcWeight := by
  let M' := M.splitNode k u u₁ u₂ pred
  let w' : M'.Vertex := ⟨((M.arrowStep e).succ, a'.dst), M'.arc_dst_mem_vertexFinset ha'⟩
  let e' : v' ⟶ w' := Arrow.mk' (M.arrowStep e) a' ha' hsrc' rfl
  have hw'_eq : w'.1 = w.1 := by
    change ((M.arrowStep e).succ, a'.dst) = w.1; rw [hdst']; exact M.arrow_succ_dst e
  refine ⟨w', p₀'.cons e', ?_, fun hk ↦ absurd hk hisucc, fun _ ↦ hw'_eq, ?_, ?_⟩
  · apply Subtype.ext; change splitProjPair k u u₁ u₂ w'.1 = w.1
    rw [splitProjPair_of_fst_ne _ _ _ _ hisucc, hw'_eq]
  · rw [M'.pathLabels_cons, M.pathLabels_cons, hlbl, M'.arrowLabel_mk',
      M.arrowLabel_eq_arrowArc_label, hlbl']
  · rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt, M'.arcWeight_mk',
      M.arcWeight_eq_arrowVal, M.arrowVal_eq_arrowArc_val, hval']

private lemma splitLift_path [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) {v : M.Vertex} (p : Quiver.Path M.rootNode v) :
    ∃ (v' : (M.splitNode k u u₁ u₂ pred).Vertex)
      (p' : Quiver.Path (M.splitNode k u u₁ u₂ pred).rootNode v'),
      splitProjVertex hwf k hroot hterm hu pred v' = v ∧
      (v'.1.1 = k → v'.1.2 ≠ u) ∧ (v.1.1 ≠ k → v'.1 = v.1) ∧
      (M.splitNode k u u₁ u₂ pred).pathLabels p' = M.pathLabels p ∧
      p'.addWeight (M.splitNode k u u₁ u₂ pred).arcWeight = p.addWeight M.arcWeight := by
  classical
  let M' := M.splitNode k u u₁ u₂ pred
  induction p with
  | nil =>
    exact ⟨M'.rootNode, Quiver.Path.nil, splitProjVertex_rootNode hwf k hroot hterm hu pred,
      fun hk ↦ absurd hk hroot.ne, fun _ ↦ rfl, by simp, by simp⟩
  | @cons v w p₀ e ih =>
    obtain ⟨v', p₀', hvproj, hvnotu, hvne, hlbl, hwt⟩ := ih
    let i := M.arrowStep e; let a := M.arrowArc e
    have ha : a ∈ M.arcs i := M.arrowArc_mem e
    have hsrc : (i.castSucc, a.src) = v.1 := M.arrow_castSucc_src e
    have hdst : (i.succ, a.dst) = w.1 := M.arrow_succ_dst e
    have hv1 : v.1.1 = i.castSucc := (congrArg Prod.fst hsrc).symm
    have hw1 : w.1.1 = i.succ := (congrArg Prod.fst hdst).symm
    by_cases hin : i.1 + 1 = k.1
    · have hisucc : i.succ = k := Fin.ext hin
      have hv'eq : v'.1 = v.1 := hvne (hv1.symm ▸ castSucc_ne_of_add_one_eq hin)
      let a' : MDArc L K := if a.dst = u then { a with dst := if pred a then u₁ else u₂ } else a
      have ha' : a' ∈ M'.arcs i := by
        rw [splitNode_arcs_in _ _ _ _ _ _ hin]; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      let w' : M'.Vertex := ⟨(i.succ, a'.dst), M'.arc_dst_mem_vertexFinset ha'⟩
      have hsrc' : (i.castSucc, a'.src) = v'.1 := by
        rw [hv'eq, ← hsrc]; have : a'.src = a.src := by dsimp [a']; split_ifs <;> rfl
        rw [this]
      let e' : v' ⟶ w' := Arrow.mk' i a' ha' hsrc' rfl
      refine ⟨w', p₀'.cons e', ?_, ?_, fun hwk ↦ absurd (hw1.trans hisucc) hwk, ?_, ?_⟩
      · apply Subtype.ext; change splitProjPair k u u₁ u₂ (i.succ, a'.dst) = w.1
        by_cases hau : a.dst = u
        · have hadst : a'.dst = if pred a then u₁ else u₂ := by simp [a', hau]
          have hor : a'.dst = u₁ ∨ a'.dst = u₂ := by rw [hadst]; split_ifs <;> simp
          simp [splitProjPair, hisucc, hor, ← hdst, hau]
        · have hadst : a'.dst = a.dst := by simp [a', hau]
          have hdst_mem : a.dst ∈ M.nodes k := hisucc ▸ hwf.dst_mem ha
          rw [splitProjPair_of_snd_ne _ _ _ _ (by rw [hadst]; exact fun h ↦ hu₁ (h ▸ hdst_mem))
            (by rw [hadst]; exact fun h ↦ hu₂ (h ▸ hdst_mem)), hadst, hdst]
      · intro _; change a'.dst ≠ u; dsimp [a']; split_ifs with hau hp
        · intro heq; rw [mdArc_dst_mk] at heq; exact hu₁ (heq ▸ hu)
        · intro heq; rw [mdArc_dst_mk] at heq; exact hu₂ (heq ▸ hu)
        · exact hau
      · rw [M'.pathLabels_cons, M.pathLabels_cons, hlbl, M'.arrowLabel_mk',
          M.arrowLabel_eq_arrowArc_label]
        have : a'.label = a.label := by dsimp [a']; split_ifs <;> rfl
        rw [this]
      · rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt, M'.arcWeight_mk',
          M.arcWeight_eq_arrowVal, M.arrowVal_eq_arrowArc_val]
        have : a'.val = a.val := by dsimp [a']; split_ifs <;> rfl
        rw [this]
    · by_cases hout : i.1 = k.1
      · have hicast : i.castSucc = k := Fin.ext hout
        have hisucc : i.succ ≠ k := succ_ne_of_val_eq hout
        have hpv : splitProjPair k u u₁ u₂ v'.1 = v.1 := congrArg Subtype.val hvproj
        have hv'1 : v'.1.1 = k := by
          by_cases hhit : v'.1.1 = k ∧ (v'.1.2 = u₁ ∨ v'.1.2 = u₂)
          · exact hhit.1
          · simp only [splitProjPair, hhit, ↓reduceIte] at hpv; rw [hpv, hv1, hicast]
        by_cases hau : a.src = u
        · have hv'12 : v'.1.2 = u₁ ∨ v'.1.2 = u₂ := by
            by_cases hhit : v'.1.1 = k ∧ (v'.1.2 = u₁ ∨ v'.1.2 = u₂)
            · exact hhit.2
            · simp only [splitProjPair, hhit, ↓reduceIte] at hpv
              exact absurd (by rw [congrArg Prod.snd hpv, ← (congrArg Prod.snd hsrc), hau])
                (hvnotu hv'1)
          rcases hv'12 with hv1_eq | hv2_eq
          · have ha' : { a with src := u₁ } ∈ M'.arcs i := by
              rw [splitNode_arcs_out _ _ _ _ _ _ hout]; exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨a, Finset.mem_filter.mpr ⟨ha, hau⟩, rfl⟩))
            exact splitLift_step_nonTarget hwf k hroot hterm hu pred e p₀' hlbl hwt ha' hisucc
              (Prod.ext (hicast.trans hv'1.symm) hv1_eq.symm) rfl rfl rfl
          · have ha' : { a with src := u₂ } ∈ M'.arcs i := by
              rw [splitNode_arcs_out _ _ _ _ _ _ hout]; exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hau⟩, rfl⟩)
            exact splitLift_step_nonTarget hwf k hroot hterm hu pred e p₀' hlbl hwt ha' hisucc
              (Prod.ext (hicast.trans hv'1.symm) hv2_eq.symm) rfl rfl rfl
        · have hv'eq : v'.1 = v.1 := by
            by_cases hhit : v'.1.1 = k ∧ (v'.1.2 = u₁ ∨ v'.1.2 = u₂)
            · simp only [splitProjPair, hhit, and_self, ↓reduceIte] at hpv
              exact absurd ((congrArg Prod.snd hsrc).trans (congrArg Prod.snd hpv).symm) hau
            · simpa [splitProjPair, hhit] using hpv
          have ha' : a ∈ M'.arcs i := by
            rw [splitNode_arcs_out _ _ _ _ _ _ hout]; exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hau⟩))
          exact splitLift_step_nonTarget hwf k hroot hterm hu pred e p₀' hlbl hwt ha' hisucc
            (hv'eq.symm ▸ hsrc) rfl rfl rfl
      · have hicast : i.castSucc ≠ k := fun h ↦
          hout (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
        have hisucc : i.succ ≠ k := fun h ↦
          hin (by simpa [Fin.val_succ] using congrArg Fin.val h)
        have ha' : a ∈ M'.arcs i := by rw [splitNode_arcs_other _ _ _ _ _ _ hin hout]; exact ha
        exact splitLift_step_nonTarget hwf k hroot hterm hu pred e p₀' hlbl hwt ha' hisucc
          ((hvne (hv1.symm ▸ hicast)).symm ▸ hsrc) rfl rfl rfl

private lemma pathLabels_cast (M : MDD n L K) {a b a' b' : M.Vertex} (q : Quiver.Path a b)
    (ha : a = a') (hb : b = b') : M.pathLabels (q.cast ha hb) = M.pathLabels q := by
  subst ha; subst hb; rfl

private lemma addWeight_cast [AddMonoid K] (M : MDD n L K) {a b a' b' : M.Vertex}
    (q : Quiver.Path a b) (ha : a = a') (hb : b = b') :
    (q.cast ha hb).addWeight M.arcWeight = q.addWeight M.arcWeight := by
  subst ha; subst hb; rfl

/-- **Exact label-and-weight path equivalence under unfiltered node splitting**: when `M` is
well-formed, `M.rootLayer < k < M.termLayer`, `u ∈ M.nodes k`, and `u₁, u₂ ∉ M.nodes k`, there
exists a root-to-terminal walk in `M.splitNode k u u₁ u₂ pred` with label sequence `xs` and weight
`w` if and only if there exists one in `M`. -/
theorem splitNode_exists_path_iff [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) (xs : List L) (w : K) :
    (∃ p' : Quiver.Path (M.splitNode k u u₁ u₂ pred).rootNode
        (M.splitNode k u u₁ u₂ pred).termNode,
        (M.splitNode k u u₁ u₂ pred).pathLabels p' = xs ∧
        p'.addWeight (M.splitNode k u u₁ u₂ pred).arcWeight = w) ↔
      (∃ p : Quiver.Path M.rootNode M.termNode,
        M.pathLabels p = xs ∧ p.addWeight M.arcWeight = w) := by
  let M' := M.splitNode k u u₁ u₂ pred; constructor
  · rintro ⟨p', hlbl, hwt⟩
    obtain ⟨p, hp_lbl, hp_wt⟩ := splitProj_path hwf k hroot hterm hu hu₁ hu₂ pred p'
    exact ⟨p.cast (splitProjVertex_rootNode hwf k hroot hterm hu pred)
      (splitProjVertex_termNode hwf k hroot hterm hu pred),
      by rw [pathLabels_cast M, hp_lbl, hlbl], by rw [addWeight_cast M, hp_wt, hwt]⟩
  · rintro ⟨p, hlbl, hwt⟩
    obtain ⟨v', p', -, -, hvne, hp'_lbl, hp'_wt⟩ :=
      splitLift_path hwf k hroot hterm hu hu₁ hu₂ pred p
    have hv'term : v' = M'.termNode := Subtype.ext (hvne hterm.ne')
    exact ⟨p'.cast rfl hv'term,
      by rw [pathLabels_cast M', hp'_lbl, hlbl], by rw [addWeight_cast M', hp'_wt, hwt]⟩

/-- Unfiltered node splitting preserves `M.Sol`. -/
theorem splitNode_sol [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).Sol = M.Sol := by
  ext xs; simp only [mem_sol_iff]
  refine ⟨fun ⟨p', hp'⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨p, h, -⟩ :=
      (splitNode_exists_path_iff hwf k hroot hterm hu hu₁ hu₂ pred _ _).mp ⟨p', hp', rfl⟩
    exact ⟨p, h⟩
  · obtain ⟨p', h, -⟩ :=
      (splitNode_exists_path_iff hwf k hroot hterm hu hu₁ hu₂ pred _ _).mpr ⟨p, hp, rfl⟩
    exact ⟨p', h⟩

/-- Unfiltered node splitting preserves `M.SolFn`. -/
theorem splitNode_solFn [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).SolFn = M.SolFn := by
  rw [solFn_def, solFn_def, splitNode_sol hwf k hroot hterm hu hu₁ hu₂ pred]

/-- Unfiltered node splitting preserves `M.shortestValue`. -/
theorem splitNode_shortestValue [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1)) (hroot : M.rootLayer < k)
    (hterm : k < M.termLayer) {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k)
    (hu₂ : u₂ ∉ M.nodes k) (pred : MDArc L K → Bool) :
    (M.splitNode k u u₁ u₂ pred).shortestValue = M.shortestValue := by
  refine le_antisymm ?_ ?_
  · rw [M.shortestValue_def, M.shortestDist_def]
    refine M.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨p', -, hp'w⟩ :=
      (splitNode_exists_path_iff hwf k hroot hterm hu hu₁ hu₂ pred _ _).mpr ⟨p, rfl, rfl⟩
    rw [← hp'w]; exact (M.splitNode k u u₁ u₂ pred).shortestValue_le_pathWeight p'
  · rw [(M.splitNode k u u₁ u₂ pred).shortestValue_def,
      (M.splitNode k u u₁ u₂ pred).shortestDist_def]
    refine (M.splitNode k u u₁ u₂ pred).isConservativeWeight.le_shortestPathDist_iff.mpr fun p' ↦ ?_
    obtain ⟨p, -, hpw⟩ :=
      (splitNode_exists_path_iff hwf k hroot hterm hu hu₁ hu₂ pred _ _).mp ⟨p', rfl, rfl⟩
    rw [← hpw]; exact M.shortestValue_le_pathWeight p

/-- Unfiltered node splitting preserves `IsRelaxed`. -/
theorem splitNode_isRelaxed [AddCommMonoid K] [LE K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hRel : M.IsRelaxed feasible obj) (k : Fin (n + 1)) (hk0 : 0 < k.1) (hkn : k.1 < n)
    {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).IsRelaxed feasible obj := by
  have hFull := hRel.isFull
  have hroot : M.rootLayer < k := by change M.rootLayer.1 < k.1; rw [hFull.rootLayer_eq]; exact hk0
  have hterm : k < M.termLayer := by change k.1 < M.termLayer.1; rw [hFull.termLayer_eq]; exact hkn
  refine ⟨splitNode_isFull hFull k hk0 hkn u u₁ u₂ pred, fun hF' x hx ↦ ?_⟩
  obtain ⟨p, hp_assign, hp_wt⟩ := hRel.2 hFull x hx
  obtain ⟨p', hp'_lbl, hp'_wt⟩ :=
    (splitNode_exists_path_iff hFull.isWellFormed k hroot hterm hu hu₁ hu₂ pred _ _).mpr
      ⟨p, rfl, rfl⟩
  refine ⟨p', List.ofFn_injective ?_, hp'_wt.symm ▸ hp_wt⟩
  rw [ofFn_pathAssign, hp'_lbl, ← ofFn_pathAssign M hFull p, hp_assign]

/-- Unfiltered node splitting preserves `IsExact`. -/
theorem splitNode_isExact [AddCommMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hEx : M.IsExact feasible obj) (k : Fin (n + 1)) (hk0 : 0 < k.1) (hkn : k.1 < n)
    {u u₁ u₂ : ℕ} (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k)
    (pred : MDArc L K → Bool) : (M.splitNode k u u₁ u₂ pred).IsExact feasible obj := by
  have hFull := hEx.isFull
  have hroot : M.rootLayer < k := by change M.rootLayer.1 < k.1; rw [hFull.rootLayer_eq]; exact hk0
  have hterm : k < M.termLayer := by change k.1 < M.termLayer.1; rw [hFull.termLayer_eq]; exact hkn
  refine ⟨splitNode_isFull hFull k hk0 hkn u u₁ u₂ pred, fun hF' ↦ ⟨fun p' ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨p, hp_lbl, hp_wt⟩ :=
      (splitNode_exists_path_iff hFull.isWellFormed k hroot hterm hu hu₁ hu₂ pred _ _).mp
        ⟨p', rfl, rfl⟩
    have hassign : (M.splitNode k u u₁ u₂ pred).pathAssign hF' p' = M.pathAssign hFull p :=
      List.ofFn_injective (by rw [ofFn_pathAssign, ofFn_pathAssign, hp_lbl])
    rw [hassign, ← hp_wt]; exact (hEx.2 hFull).1 p
  · obtain ⟨p, hp_assign, hp_wt⟩ := (hEx.2 hFull).2 x hx
    obtain ⟨p', hp'_lbl, hp'_wt⟩ :=
      (splitNode_exists_path_iff hFull.isWellFormed k hroot hterm hu hu₁ hu₂ pred _ _).mpr
        ⟨p, rfl, rfl⟩
    refine ⟨p', List.ofFn_injective ?_, hp'_wt.trans hp_wt⟩
    rw [ofFn_pathAssign, hp'_lbl, ← ofFn_pathAssign M hFull p, hp_assign]

/-- **Positive-branch separation guarantee (assignment-label split rule)**:
if every incoming arc `b ∈ M.arcs i` targeting `u` with `pred b = true` either carries label `φ`
or originates at a parent `v` with `φ ∈ M.allDown v`, then every root-to-`(k, u₁)` walk in the
split MDD `M'` carries label `φ`, i.e., `φ ∈ M'.allDown u₁Node`. -/
theorem splitNode_mem_allDown_pos [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u u₁ u₂ : ℕ}
    (hu : u ∈ M.nodes k) (hu₁ : u₁ ∉ M.nodes k) (hu₂ : u₂ ∉ M.nodes k) (hne : u₁ ≠ u₂)
    (pred : MDArc L K → Bool) (φ : L)
    (hpred : ∀ (i : Fin n) (b : MDArc L K) (hb : b ∈ M.arcs i),
      i.1 + 1 = k.1 → b.dst = u → pred b = true →
      b.label = φ ∨ φ ∈ M.allDown ⟨(i.castSucc, b.src), M.arc_src_mem_vertexFinset hb⟩)
    (u₁Node : (M.splitNode k u u₁ u₂ pred).Vertex) (hu₁Node : u₁Node.1 = (k, u₁)) :
    φ ∈ (M.splitNode k u u₁ u₂ pred).allDown u₁Node := by
  classical
  let M' := M.splitNode k u u₁ u₂ pred
  have hu₁_ne_root : u₁Node ≠ M'.rootNode := fun h ↦
    hroot.ne' (by simpa [hu₁Node, M'] using congrArg (fun v : M'.Vertex ↦ v.1.1) h)
  intro p'; cases p' with
  | nil => exact absurd rfl hu₁_ne_root
  | @cons v' _ p₀' e' =>
    let i := M'.arrowStep e'; let a := M'.arrowArc e'
    have ha : a ∈ M'.arcs i := M'.arrowArc_mem e'
    have hsrc : (i.castSucc, a.src) = v'.1 := M'.arrow_castSucc_src e'
    have hdst : (i.succ, a.dst) = u₁Node.1 := M'.arrow_succ_dst e'
    have hin : i.1 + 1 = k.1 := by
      simpa [Fin.val_succ] using congrArg Fin.val (congrArg Prod.fst (hdst.trans hu₁Node))
    have hadst : a.dst = u₁ := congrArg Prod.snd (hdst.trans hu₁Node)
    rw [splitNode_arcs_in _ _ _ _ _ _ hin] at ha; obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
    have hbu : b.dst = u := by
      by_contra hne_u; have hadst_b : a.dst = b.dst := by rw [← hba]; simp [hne_u]
      exact hu₁ (hadst ▸ hadst_b ▸ (Fin.ext hin : i.succ = k) ▸ hwf.dst_mem hb)
    have hpred_b : pred b = true := by
      have hadst_if : a.dst = if pred b then u₁ else u₂ := by rw [← hba]; simp [hbu]
      cases hpb : pred b; · rw [hpb] at hadst_if; exact absurd (hadst.symm.trans hadst_if) hne
      · rfl
    have hlbl_eq : M'.arrowLabel e' = b.label := by
      change a.label = b.label; rw [← hba]; simp [hbu]
    rw [M'.pathLabels_cons, List.mem_append, List.mem_singleton, hlbl_eq]
    rcases hpred i b hb hin hbu hpred_b with hbl | hball
    · exact Or.inr hbl.symm
    · left
      obtain ⟨p₀, hp₀_lbl, -⟩ := splitProj_path hwf k hroot hterm hu hu₁ hu₂ pred p₀'
      have hvproj : splitProjVertex hwf k hroot hterm hu pred v' =
          ⟨(i.castSucc, b.src), M.arc_src_mem_vertexFinset hb⟩ := by
        apply Subtype.ext; have hbsrc : b.src = a.src := by rw [← hba]; simp [hbu]
        change splitProjPair k u u₁ u₂ v'.1 = (i.castSucc, b.src)
        rw [splitProjPair_of_fst_ne _ _ _ _
          ((congrArg Prod.fst hsrc).symm.trans_ne (castSucc_ne_of_add_one_eq hin)), ← hsrc, hbsrc]
      have hrt := splitProjVertex_rootNode hwf k hroot hterm (u₁ := u₁) (u₂ := u₂) hu pred
      have hmem : φ ∈ M.pathLabels (p₀.cast hrt hvproj) := hball (p₀.cast hrt hvproj)
      rwa [pathLabels_cast M p₀ hrt hvproj, hp₀_lbl] at hmem

end NodeSplitting

/-! ### Sound Arc Filtering and Monotone Bound Strengthening -/

section ArcFiltering
variable {n : ℕ} {L K : Type*}

/-- Filter the arcs of `M` by a per-layer predicate `keep : Fin n → MDArc L K → Bool`, leaving all
layer node sets unchanged. -/
def filterArcs (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) : MDD n L K where
  rootLayer := M.rootLayer
  termLayer := M.termLayer
  root := M.root
  terminal := M.terminal
  nodes := M.nodes
  arcs i := (M.arcs i).filter fun a ↦ keep i a = true

@[simp] lemma filterArcs_rootLayer (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).rootLayer = M.rootLayer := rfl

@[simp] lemma filterArcs_termLayer (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).termLayer = M.termLayer := rfl

@[simp] lemma filterArcs_root (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).root = M.root := rfl

@[simp] lemma filterArcs_terminal (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).terminal = M.terminal := rfl

@[simp] lemma filterArcs_nodes (M : MDD n L K) (keep : Fin n → MDArc L K → Bool)
    (i : Fin (n + 1)) : (M.filterArcs keep).nodes i = M.nodes i := rfl

lemma filterArcs_arcs_subset (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) (i : Fin n) :
    (M.filterArcs keep).arcs i ⊆ M.arcs i := Finset.filter_subset _ _

/-- Arc filtering leaves layer widths and total width unchanged. -/
@[simp] theorem filterArcs_width (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).width = M.width := by
  have hl : (M.filterArcs keep).layerWidth = M.layerWidth := funext fun _ ↦ rfl
  rw [width_def, width_def, hl]

/-- Arc filtering preserves `IsWellFormed`. -/
theorem filterArcs_isWellFormed {M : MDD n L K} (hwf : M.IsWellFormed)
    (keep : Fin n → MDArc L K → Bool) : (M.filterArcs keep).IsWellFormed := by
  rw [isWellFormed_iff]
  exact ⟨hwf.rootLayer_le, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
    fun i a ha ↦ hwf.2.2.2.2 i a (M.filterArcs_arcs_subset keep i ha)⟩

/-- Arc filtering preserves `IsFull`. -/
theorem filterArcs_isFull {M : MDD n L K} (hFull : M.IsFull)
    (keep : Fin n → MDArc L K → Bool) : (M.filterArcs keep).IsFull :=
  ⟨filterArcs_isWellFormed hFull.isWellFormed keep, hFull.rootLayer_eq, hFull.termLayer_eq⟩

private lemma filterArcs_vertexFinset_subset (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).vertexFinset ⊆ M.vertexFinset := by
  classical intro x hx; rw [vertexFinset_def] at hx ⊢
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_image, true_and] at hx ⊢
  rcases hx with hx | hx | ⟨i, u, hu, rfl⟩ | ⟨i, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inl ⟨i, u, hu, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl ⟨a, M.filterArcs_arcs_subset keep i ha, rfl⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr ⟨a, M.filterArcs_arcs_subset keep i ha, rfl⟩⟩))

private def filterEmbedVertex (M : MDD n L K) (keep : Fin n → MDArc L K → Bool)
    (v : (M.filterArcs keep).Vertex) : M.Vertex :=
  ⟨v.1, M.filterArcs_vertexFinset_subset keep v.2⟩

private def filterEmbedArrow (M : MDD n L K) (keep : Fin n → MDArc L K → Bool)
    {u v : (M.filterArcs keep).Vertex} (e : u ⟶ v) :
    filterEmbedVertex M keep u ⟶ filterEmbedVertex M keep v :=
  Arrow.mk' ((M.filterArcs keep).arrowStep e) ((M.filterArcs keep).arrowArc e)
    (M.filterArcs_arcs_subset keep _ ((M.filterArcs keep).arrowArc_mem e))
    ((M.filterArcs keep).arrow_castSucc_src e) ((M.filterArcs keep).arrow_succ_dst e)

private def filterEmbedPath (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    ∀ {u v : (M.filterArcs keep).Vertex}, Quiver.Path u v →
      Quiver.Path (filterEmbedVertex M keep u) (filterEmbedVertex M keep v)
  | _, _, .nil => .nil
  | _, _, .cons p e => (filterEmbedPath M keep p).cons (filterEmbedArrow M keep e)

private lemma filterEmbedPath_labels (M : MDD n L K) (keep : Fin n → MDArc L K → Bool)
    {u v : (M.filterArcs keep).Vertex} (p : Quiver.Path u v) :
    M.pathLabels (filterEmbedPath M keep p) = (M.filterArcs keep).pathLabels p := by
  induction p with
  | nil => simp [filterEmbedPath]
  | cons p e ih =>
    rw [filterEmbedPath, M.pathLabels_cons, (M.filterArcs keep).pathLabels_cons, ih]; rfl

private lemma filterEmbedPath_addWeight [AddMonoid K] (M : MDD n L K)
    (keep : Fin n → MDArc L K → Bool) {u v : (M.filterArcs keep).Vertex} (p : Quiver.Path u v) :
    (filterEmbedPath M keep p).addWeight M.arcWeight =
      p.addWeight (M.filterArcs keep).arcWeight := by
  induction p with
  | nil => simp [filterEmbedPath]
  | cons p e ih =>
    rw [filterEmbedPath, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, ih]; rfl

/-- Predicate stating that every arrow traversed along a walk `p` in `M` is kept by `keep`. -/
def PathKept (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    ∀ {u v : M.Vertex}, Quiver.Path u v → Prop
  | _, _, .nil => True
  | _, _, .cons p e => M.PathKept keep p ∧ keep (M.arrowStep e) (M.arrowArc e) = true

@[simp] lemma pathKept_nil (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) (u : M.Vertex) :
    M.PathKept keep (Quiver.Path.nil : Quiver.Path u u) ↔ True := by simp [PathKept]

@[simp] lemma pathKept_cons (M : MDD n L K) (keep : Fin n → MDArc L K → Bool)
    {u v w : M.Vertex} (p : Quiver.Path u v) (e : v ⟶ w) :
    M.PathKept keep (p.cons e) ↔
      M.PathKept keep p ∧ keep (M.arrowStep e) (M.arrowArc e) = true := by simp [PathKept]

private lemma filterLiftPath [AddMonoid K] (M : MDD n L K) (keep : Fin n → MDArc L K → Bool)
    {u v : M.Vertex} (u' : (M.filterArcs keep).Vertex) (hu' : u'.1 = u.1)
    (p : Quiver.Path u v) (hkept : M.PathKept keep p) :
    ∃ (v' : (M.filterArcs keep).Vertex) (p' : Quiver.Path u' v'),
      v'.1 = v.1 ∧ (M.filterArcs keep).pathLabels p' = M.pathLabels p ∧
      p'.addWeight (M.filterArcs keep).arcWeight = p.addWeight M.arcWeight := by
  induction p with
  | nil => exact ⟨u', Quiver.Path.nil, hu', by simp, by simp⟩
  | cons p₀ e ih =>
    rw [pathKept_cons] at hkept
    obtain ⟨v₀', p₀', hv₀', hlbl, hwt⟩ := ih hkept.1
    have ha' : M.arrowArc e ∈ (M.filterArcs keep).arcs (M.arrowStep e) :=
      Finset.mem_filter.mpr ⟨M.arrowArc_mem e, hkept.2⟩
    let v₁' : (M.filterArcs keep).Vertex :=
      ⟨((M.arrowStep e).succ, (M.arrowArc e).dst), (M.filterArcs keep).arc_dst_mem_vertexFinset ha'⟩
    let e' : v₀' ⟶ v₁' :=
      Arrow.mk' (M.arrowStep e) (M.arrowArc e) ha' ((M.arrow_castSucc_src e).trans hv₀'.symm) rfl
    refine ⟨v₁', p₀'.cons e', M.arrow_succ_dst e, ?_, ?_⟩
    · rw [(M.filterArcs keep).pathLabels_cons, M.pathLabels_cons, hlbl]; rfl
    · rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt]; rfl

/-- Arc filtering can only shrink the solution set: `(M.filterArcs keep).Sol ⊆ M.Sol`. -/
theorem filterArcs_sol_subset (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).Sol ⊆ M.Sol :=
  fun _ ⟨p, hp⟩ ↦ ⟨filterEmbedPath M keep p, hp ▸ filterEmbedPath_labels M keep p⟩

/-- Arc filtering can only shrink `M.SolFn`. -/
theorem filterArcs_solFn_subset (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    (M.filterArcs keep).SolFn ⊆ M.SolFn :=
  fun _ hx ↦ M.filterArcs_sol_subset keep hx

/-- **Monotone bound strengthening**: arc filtering never decreases `M.shortestValue`. -/
theorem shortestValue_le_filterArcs [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) :
    M.shortestValue ≤ (M.filterArcs keep).shortestValue := by
  rw [(M.filterArcs keep).shortestValue_def, (M.filterArcs keep).shortestDist_def]
  refine (M.filterArcs keep).isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
  rw [← filterEmbedPath_addWeight M keep p]
  exact M.shortestValue_le_pathWeight (filterEmbedPath M keep p)

/-- Soundness predicate for arc filtering with respect to `(feasible, obj)`:
for every `hFull : M.IsFull` and every feasible assignment `x ∈ feasible`, there exists a
root-to-terminal walk `p` in `M` with `M.pathAssign hFull p = x`, `p.addWeight M.arcWeight ≤ obj x`,
and every arrow along `p` kept by `keep`. -/
def IsSoundArcFilter [LE K] [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) (keep : Fin n → MDArc L K → Bool) : Prop :=
  ∀ hFull : M.IsFull, ∀ x ∈ feasible,
    ∃ p : Quiver.Path M.rootNode M.termNode,
      M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight ≤ obj x ∧ M.PathKept keep p

lemma isSoundArcFilter_def [LE K] [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) (keep : Fin n → MDArc L K → Bool) :
    M.IsSoundArcFilter feasible obj keep =
      (∀ hFull : M.IsFull, ∀ x ∈ feasible,
        ∃ p : Quiver.Path M.rootNode M.termNode,
          M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight ≤ obj x ∧ M.PathKept keep p) := rfl

@[simp, grind =] lemma isSoundArcFilter_iff [LE K] [AddMonoid K] (M : MDD n L K)
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} {keep : Fin n → MDArc L K → Bool} :
    M.IsSoundArcFilter feasible obj keep ↔
      ∀ hFull : M.IsFull, ∀ x ∈ feasible,
        ∃ p : Quiver.Path M.rootNode M.termNode,
          M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight ≤ obj x ∧ M.PathKept keep p := Iff.rfl

/-- Sufficient feasibility-based soundness criterion: if `M.IsRelaxed feasible obj` and every
root-to-terminal walk encoding a feasible assignment has all arrows kept by `keep`, then `keep` is
a sound arc filter. -/
theorem isSoundArcFilter_of_no_feasible_path [LE K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} {keep : Fin n → MDArc L K → Bool}
    (hRel : M.IsRelaxed feasible obj)
    (hdrop : ∀ (hFull : M.IsFull) (p : Quiver.Path M.rootNode M.termNode),
      M.pathAssign hFull p ∈ feasible → M.PathKept keep p) :
    M.IsSoundArcFilter feasible obj keep := fun hFull x hx ↦
  let ⟨p, hp_assign, hp_wt⟩ := hRel.2 hFull x hx
  ⟨p, hp_assign, hp_wt, hdrop hFull p (hp_assign.symm ▸ hx)⟩

/-- **Relaxation preservation under sound arc filtering**: if `M.IsFull` and
`M.IsSoundArcFilter feasible obj keep`, then `(M.filterArcs keep).IsRelaxed feasible obj`. -/
theorem IsSoundArcFilter.filterArcs_isRelaxed [LE K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} {keep : Fin n → MDArc L K → Bool}
    (hFull : M.IsFull) (hsound : M.IsSoundArcFilter feasible obj keep) :
    (M.filterArcs keep).IsRelaxed feasible obj := by
  refine ⟨filterArcs_isFull hFull keep, fun hF' x hx ↦ ?_⟩
  obtain ⟨p, hp_assign, hp_wt, hkept⟩ := hsound hFull x hx
  obtain ⟨v', p', hv', hp'_lbl, hp'_wt⟩ :=
    filterLiftPath M keep (M.filterArcs keep).rootNode rfl p hkept
  have hv'_term : v' = (M.filterArcs keep).termNode := Subtype.ext hv'
  refine ⟨p'.cast rfl hv'_term, List.ofFn_injective ?_, ?_⟩
  · rw [ofFn_pathAssign, pathLabels_cast (M.filterArcs keep), hp'_lbl,
      ← ofFn_pathAssign M hFull p, hp_assign]
  · rw [addWeight_cast (M.filterArcs keep), hp'_wt]; exact hp_wt

end ArcFiltering

end MDD

/-! ### Concrete `[Nontrivial]` Split-and-Filter Strengthening Witness -/

section SeparationWitness

/-- Split `sampleRelaxedMDD` at layer `1` (node `0` split into fresh nodes `1` and `2`) separating
incoming label `0` (`u₁ = 1`) from other labels (`u₂ = 2`). -/
noncomputable def sampleSplitMDD : MDD 3 ℕ ℤ :=
  sampleRelaxedMDD.splitNode 1 0 1 2 (fun a ↦ decide (a.label = 0))

/-- Arc filter on `sampleSplitMDD` removing the infeasible duplicate-label arc `⟨1, 0, 0, 0⟩` at
step `1` (since label `0` is already in `allDown` of node `(1, 1)`). -/
def sampleDupFilter (i : Fin 3) (a : MDArc ℕ ℤ) : Bool :=
  !(decide (i = 1) && decide (a.src = 1) && decide (a.label = 0))

/-- Refined MDD obtained from `sampleRelaxedMDD` by splitting node `(1, 0)` on label `φ = 0` and
filtering the infeasible duplicate-label arc `⟨1, 0, 0, 0⟩`. -/
noncomputable def sampleRefinedMDD : MDD 3 ℕ ℤ :=
  sampleSplitMDD.filterArcs sampleDupFilter

private lemma sampleSplitMDD_isFull : sampleSplitMDD.IsFull :=
  sampleRelaxedMDD.splitNode_isFull sampleRelaxedMDD_isFull 1 (by decide) (by decide) 0 1 2 _

private lemma sampleSplitMDD_shortestValue :
    sampleSplitMDD.shortestValue = ((4 : ℤ) : WithTop ℤ) :=
  (MDD.splitNode_shortestValue sampleRelaxedMDD_isFull.isWellFormed 1 (by decide) (by decide)
    (u := 0) (u₁ := 1) (u₂ := 2) (by decide) (by decide) (by decide)
    (fun a ↦ decide (a.label = 0))).trans sampleRelaxedMDD_shortestValue

private lemma sampleRelaxedMDD_layer1_inexact :
    let u₁ : sampleRelaxedMDD.Vertex := ⟨(1, 0), sampleRelaxedMDD.mem_vertexFinset_of_mem_nodes
      (i := 1) (u := 0) (by decide)⟩
    u₁ ∈ sampleRelaxedMDD.selectSplitNodes 1 0 ∧ ¬ sampleRelaxedMDD.IsSeqExactNode u₁ := by
  intro u₁; have hmem : u₁ ∈ sampleRelaxedMDD.selectSplitNodes 1 0 := by
    refine ⟨rfl, by decide, ?_, ?_⟩
    · refine ⟨Quiver.Path.nil.cons (MDD.Arrow.mk' 0 ⟨0, 0, 0, 0⟩ (by decide) rfl rfl), ?_⟩
      rw [sampleRelaxedMDD.pathLabels_cons, sampleRelaxedMDD.pathLabels_nil, List.nil_append,
        List.mem_singleton]; rfl
    · intro hall
      have h0 := hall (Quiver.Path.nil.cons (MDD.Arrow.mk' 0 ⟨0, 0, 1, 3⟩ (by decide) rfl rfl))
      rw [sampleRelaxedMDD.pathLabels_cons, sampleRelaxedMDD.pathLabels_nil, List.nil_append,
        List.mem_singleton] at h0
      exact absurd (show (0 : ℕ) = 1 from h0) (by decide)
  exact ⟨hmem, MDD.not_isSeqExactNode_of_mem_selectSplitNodes hmem⟩

private lemma sampleSplitMDD_pos_allDown :
    let u₁ : sampleSplitMDD.Vertex := ⟨(1, 1), sampleSplitMDD.mem_vertexFinset_of_mem_nodes
      (i := 1) (u := 1) (by
        classical rw [sampleSplitMDD, MDD.splitNode_nodes_target]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩
    0 ∈ sampleSplitMDD.allDown u₁ := by
  intro u₁
  refine MDD.splitNode_mem_allDown_pos sampleRelaxedMDD_isFull.isWellFormed 1 (by decide)
    (by decide) (u := 0) (u₁ := 1) (u₂ := 2) (by decide) (by decide) (by decide) (by decide)
    (fun a ↦ decide (a.label = 0)) 0 ?_ u₁ rfl
  intro _ _ _ _ _ hpred; exact Or.inl (of_decide_eq_true hpred)

private lemma path3_cases {M : MDD 3 ℕ ℤ} (hFull : M.IsFull)
    (p : Quiver.Path M.rootNode M.termNode) :
    ∃ (u₁ u₂ : M.Vertex) (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ M.termNode),
      p = ((Quiver.Path.nil.cons e₀).cons e₁).cons e₂ ∧
      M.arrowStep e₀ = 0 ∧ M.arrowStep e₁ = 1 ∧ M.arrowStep e₂ = 2 := by
  have hp_len : p.length = 3 := by
    have h := M.path_length_add_layer p
    rw [M.rootNode_val, M.termNode_val, hFull.rootLayer_eq, hFull.termLayer_eq] at h; simpa using h
  obtain ⟨u₂, p₂, e₂, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp (by omega)
  have hp₂_len : p₂.length = 2 := Nat.succ.inj (by simpa using hp_len)
  obtain ⟨u₁, p₁, e₁, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₂).mp (by omega)
  have hp₁_len : p₁.length = 1 := Nat.succ.inj (by simpa using hp₂_len)
  obtain ⟨u₀, p₀, e₀, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp (by omega)
  have hp₀_len : p₀.length = 0 := Nat.succ.inj (by simpa using hp₁_len)
  obtain rfl := Quiver.Path.eq_of_length_zero p₀ hp₀_len
  obtain rfl := Quiver.Path.eq_nil_of_length_zero p₀ hp₀_len
  have hs0 : M.arrowStep e₀ = 0 := Fin.ext <| by
    have h := congrArg Prod.fst (M.arrow_castSucc_src e₀)
    rw [M.rootNode_val, hFull.rootLayer_eq] at h
    simpa [Fin.val_castSucc] using congrArg Fin.val h
  have hu1 : u₁.1.1.1 = 1 := by
    have h := M.arrow_layer_succ e₀; rw [M.rootNode_val, hFull.rootLayer_eq] at h; simpa using h
  have hs1 : M.arrowStep e₁ = 1 := Fin.ext <| by
    simpa [Fin.val_castSucc, hu1] using
      congrArg Fin.val (congrArg Prod.fst (M.arrow_castSucc_src e₁))
  have hu2 : u₂.1.1.1 = 2 := by have h := M.arrow_layer_succ e₁; omega
  have hs2 : M.arrowStep e₂ = 2 := Fin.ext <| by
    simpa [Fin.val_castSucc, hu2] using
      congrArg Fin.val (congrArg Prod.fst (M.arrow_castSucc_src e₂))
  exact ⟨u₁, u₂, e₀, e₁, e₂, rfl, hs0, hs1, hs2⟩

private lemma sampleRelaxedMDD_arcs_0 :
    sampleRelaxedMDD.arcs 0 = { ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 3⟩ } := rfl

private lemma sampleRelaxedMDD_arcs_1 :
    sampleRelaxedMDD.arcs 1 = { ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 1⟩ } := rfl

private lemma sampleRelaxedMDD_arcs_2 :
    sampleRelaxedMDD.arcs 2 = { ⟨0, 0, 2, 4⟩ } := rfl

private lemma sampleSplitMDD_arcs_0 :
    sampleSplitMDD.arcs 0 = { ⟨0, 1, 0, 0⟩, ⟨0, 2, 1, 3⟩ } := by
  classical
  rw [sampleSplitMDD, MDD.splitNode_arcs_in _ _ _ _ _ _ (by decide), sampleRelaxedMDD_arcs_0]
  decide

private lemma sampleSplitMDD_arcs_1 :
    sampleSplitMDD.arcs 1 = { ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 0, 0⟩, ⟨2, 0, 1, 1⟩ } := by
  classical
  rw [sampleSplitMDD, MDD.splitNode_arcs_out _ _ _ _ _ _ (by decide), sampleRelaxedMDD_arcs_1]
  ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]; constructor
  · rintro ((⟨rfl | rfl, hne⟩ | ⟨b, ⟨rfl | rfl, -⟩, rfl⟩) | ⟨b, ⟨rfl | rfl, -⟩, rfl⟩)
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr ⟨⟨0, 0, 0, 0⟩, ⟨Or.inl rfl, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨0, 0, 1, 1⟩, ⟨Or.inr rfl, rfl⟩, rfl⟩)
    · exact Or.inr ⟨⟨0, 0, 0, 0⟩, ⟨Or.inl rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨0, 0, 1, 1⟩, ⟨Or.inr rfl, rfl⟩, rfl⟩

private lemma sampleSplitMDD_arcs_2 :
    sampleSplitMDD.arcs 2 = { ⟨0, 0, 2, 4⟩ } := by
  rw [sampleSplitMDD, MDD.splitNode_arcs_other _ _ _ _ _ _ (by decide) (by decide),
    sampleRelaxedMDD_arcs_2]

private lemma pathAssign3_apply0 {M : MDD 3 ℕ ℤ} (hFull : M.IsFull)
    {u₁ u₂ : M.Vertex} (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ M.termNode) :
    M.pathAssign hFull (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂) 0 = (M.arrowArc e₀).label := by
  have h := congrArg (fun l : List ℕ ↦ l[0]?)
    (M.ofFn_pathAssign hFull (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂))
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    M.pathLabels_cons, M.pathLabels_cons, M.pathLabels_cons, M.pathLabels_nil] at h
  exact Option.some.inj h

private lemma pathAssign3_apply1 {M : MDD 3 ℕ ℤ} (hFull : M.IsFull)
    {u₁ u₂ : M.Vertex} (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ M.termNode) :
    M.pathAssign hFull (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂) 1 = (M.arrowArc e₁).label := by
  have h := congrArg (fun l : List ℕ ↦ l[1]?)
    (M.ofFn_pathAssign hFull (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂))
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    M.pathLabels_cons, M.pathLabels_cons, M.pathLabels_cons, M.pathLabels_nil] at h
  exact Option.some.inj h

private lemma sampleRefinedMDD_isRelaxed :
    sampleRefinedMDD.IsRelaxed sampleFeasible sampleObj := by
  have hRelSplit : sampleSplitMDD.IsRelaxed sampleFeasible sampleObj :=
    MDD.splitNode_isRelaxed sampleRelaxedMDD_isRelaxed 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) _
  refine (MDD.isSoundArcFilter_of_no_feasible_path hRelSplit
    fun hFull p hpfeas ↦ ?_).filterArcs_isRelaxed sampleSplitMDD_isFull
  obtain ⟨u₁, u₂, e₀, e₁, e₂, rfl, hs0, hs1, hs2⟩ := path3_cases hFull p
  have ha0 : sampleSplitMDD.arrowArc e₀ ∈ ({ ⟨0, 1, 0, 0⟩, ⟨0, 2, 1, 3⟩ } : Finset _) := by
    rw [← sampleSplitMDD_arcs_0, ← hs0]; exact sampleSplitMDD.arrowArc_mem e₀
  have ha1 : sampleSplitMDD.arrowArc e₁ ∈
      ({ ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 0, 0⟩, ⟨2, 0, 1, 1⟩ } : Finset _) := by
    rw [← sampleSplitMDD_arcs_1, ← hs1]; exact sampleSplitMDD.arrowArc_mem e₁
  have hdst0_src1 : (sampleSplitMDD.arrowArc e₀).dst = (sampleSplitMDD.arrowArc e₁).src :=
    (congrArg Prod.snd (sampleSplitMDD.arrow_succ_dst e₀)).trans
      (congrArg Prod.snd (sampleSplitMDD.arrow_castSucc_src e₁)).symm
  rw [MDD.pathKept_cons, MDD.pathKept_cons, MDD.pathKept_cons, MDD.pathKept_nil]
  refine ⟨⟨⟨trivial, by rw [hs0]; simp [sampleDupFilter]⟩, ?_⟩,
    by rw [hs2]; simp [sampleDupFilter]⟩
  rw [hs1]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha0 ha1
  rcases ha1 with h1 | h1 | h1 | h1
  · exfalso
    have hsrc1 : (sampleSplitMDD.arrowArc e₁).src = 1 := congrArg MDArc.src h1
    have hlbl1 : (sampleSplitMDD.arrowArc e₁).label = 0 := congrArg MDArc.label h1
    have hlbl0 : (sampleSplitMDD.arrowArc e₀).label = 0 := by
      rcases ha0 with h0 | h0
      · exact congrArg MDArc.label h0
      · have hdst0 : (sampleSplitMDD.arrowArc e₀).dst = 2 := congrArg MDArc.dst h0; omega
    have hx0 := (pathAssign3_apply0 hFull e₀ e₁ e₂).trans hlbl0
    have hx1 := (pathAssign3_apply1 hFull e₀ e₁ e₂).trans hlbl1
    rcases hpfeas with hEq | hEq
    · rw [hEq] at hx1; exact absurd hx1 (by decide)
    · rw [hEq] at hx0; exact absurd hx0 (by decide)
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide

private lemma sampleRefinedMDD_shortestValue :
    sampleRefinedMDD.shortestValue = ((5 : ℤ) : WithTop ℤ) := by
  have hFull : sampleRefinedMDD.IsFull :=
    MDD.filterArcs_isFull sampleSplitMDD_isFull sampleDupFilter
  have hle : sampleRefinedMDD.shortestValue ≤ ((5 : ℤ) : WithTop ℤ) := by
    simpa [sampleProbOptVal] using
      sampleRefinedMDD_isRelaxed.shortestValue_le_probOptVal_of_finite sampleFeasible_finite
  refine le_antisymm hle ?_
  rw [sampleRefinedMDD.shortestValue_def, sampleRefinedMDD.shortestDist_def]
  refine sampleRefinedMDD.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
  obtain ⟨u₁, u₂, e₀, e₁, e₂, rfl, hs0, hs1, hs2⟩ := path3_cases hFull p
  have ha0 : sampleRefinedMDD.arrowArc e₀ ∈ ({ ⟨0, 1, 0, 0⟩, ⟨0, 2, 1, 3⟩ } : Finset _) := by
    have hm := sampleSplitMDD.filterArcs_arcs_subset sampleDupFilter 0
      (hs0 ▸ sampleRefinedMDD.arrowArc_mem e₀)
    rwa [sampleSplitMDD_arcs_0] at hm
  have ha1_filt : sampleRefinedMDD.arrowArc e₁ ∈
      (sampleSplitMDD.arcs 1).filter (fun a ↦ sampleDupFilter 1 a = true) :=
    hs1 ▸ sampleRefinedMDD.arrowArc_mem e₁
  have ha1 : sampleRefinedMDD.arrowArc e₁ ∈
      ({ ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 0, 0⟩, ⟨2, 0, 1, 1⟩ } : Finset _) := by
    have hm := (Finset.mem_filter.mp ha1_filt).1; rwa [sampleSplitMDD_arcs_1] at hm
  have hkeep1 : sampleDupFilter 1 (sampleRefinedMDD.arrowArc e₁) = true :=
    (Finset.mem_filter.mp ha1_filt).2
  have ha2 : sampleRefinedMDD.arrowArc e₂ = ⟨0, 0, 2, 4⟩ := by
    have hm := sampleSplitMDD.filterArcs_arcs_subset sampleDupFilter 2
      (hs2 ▸ sampleRefinedMDD.arrowArc_mem e₂)
    rw [sampleSplitMDD_arcs_2, Finset.mem_singleton] at hm; exact hm
  have hdst0_src1 : (sampleRefinedMDD.arrowArc e₀).dst = (sampleRefinedMDD.arrowArc e₁).src :=
    (congrArg Prod.snd (sampleRefinedMDD.arrow_succ_dst e₀)).trans
      (congrArg Prod.snd (sampleRefinedMDD.arrow_castSucc_src e₁)).symm
  rw [WithTop.coe_le_coe, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons,
    Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]
  change 5 ≤ (sampleRefinedMDD.arrowArc e₀).val + (sampleRefinedMDD.arrowArc e₁).val +
    (sampleRefinedMDD.arrowArc e₂).val
  rw [ha2]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha0 ha1
  rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 | h1 | h1
  · exfalso; rw [h1] at hkeep1; exact absurd hkeep1 (by decide)
  · rw [h0, h1]; decide
  · exfalso; rw [h0, h1] at hdst0_src1; simp at hdst0_src1
  · exfalso; rw [h0, h1] at hdst0_src1; simp at hdst0_src1
  · exfalso; rw [h0, h1] at hdst0_src1; simp at hdst0_src1
  · exfalso; rw [h0, h1] at hdst0_src1; simp at hdst0_src1
  · rw [h0, h1]; decide
  · rw [h0, h1]; decide

/-- Concrete `[Nontrivial]` separation witness on `sampleRelaxedMDD` (`n = 3`):
1. Layer-1 node `(1, 0)` of `sampleRelaxedMDD` lies in `selectSplitNodes 1 0` and is not
   sequencing-exact.
2. Unfiltered splitting into `sampleSplitMDD` preserves `shortestValue = 4` while enforcing
   `0 ∈ sampleSplitMDD.allDown (1, 1)`.
3. Filtering the infeasible duplicate-label arc `⟨1, 0, 0, 0⟩` produces `sampleRefinedMDD`, which
   remains relaxed for `(sampleFeasible, sampleObj)` and strictly strengthens `shortestValue` from
   `4` to `5`. -/
theorem exists_nontrivial_split_filter_strengthening :
    Nontrivial (Fin 3) ∧
      (∃ u : sampleRelaxedMDD.Vertex,
        u ∈ sampleRelaxedMDD.selectSplitNodes 1 0 ∧ ¬ sampleRelaxedMDD.IsSeqExactNode u) ∧
      (∃ u₁ : sampleSplitMDD.Vertex, u₁.1 = (1, 1) ∧ 0 ∈ sampleSplitMDD.allDown u₁) ∧
      sampleSplitMDD.shortestValue = sampleRelaxedMDD.shortestValue ∧
      sampleRefinedMDD.IsRelaxed sampleFeasible sampleObj ∧
      sampleRelaxedMDD.shortestValue < sampleRefinedMDD.shortestValue ∧
      sampleRefinedMDD.shortestValue = ((5 : ℤ) : WithTop ℤ) := by
  let u₁ : sampleSplitMDD.Vertex := ⟨(1, 1), sampleSplitMDD.mem_vertexFinset_of_mem_nodes
    (i := 1) (u := 1) (by
      classical rw [sampleSplitMDD, MDD.splitNode_nodes_target]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩
  refine ⟨inferInstance, ⟨_, sampleRelaxedMDD_layer1_inexact⟩,
    ⟨u₁, rfl, sampleSplitMDD_pos_allDown⟩,
    sampleSplitMDD_shortestValue.trans sampleRelaxedMDD_shortestValue.symm,
    sampleRefinedMDD_isRelaxed, ?_, sampleRefinedMDD_shortestValue⟩
  rw [sampleRelaxedMDD_shortestValue, sampleRefinedMDD_shortestValue]
  exact WithTop.coe_lt_coe.mpr (by decide)

end SeparationWitness

end Optimization.DecisionDiagram
