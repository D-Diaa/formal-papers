module

public import PaperLib.Statistics.Bayesian.RegressionTree
public import PaperLib.Statistics.Bayesian.LinearMarginalLikelihood
public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation

/-!
# BART Metropolis-Hastings Tree Samplers and Irreducibility

This module formalizes Bayesian Additive Regression Trees (BART) and Bayesian CART
Metropolis-Hastings Markov chain Monte Carlo samplers over finite spaces of proper
axis-aligned binary regression trees and tree structure ensembles on
$\mathcal{X} = \mathrm{Fin}\, d \to \mathrm{Fin}\, B$.

We define the four classical structural tree proposal moves (`grow`, `prune`, `change`, and
`swap`), establish their combinatorial invariants (leaf counts, split-feature conservation,
grow-prune duality, symmetry on proper trees, and reachability from the single-leaf tree),
construct single-tree and single-coordinate ensemble proposal matrices, form the marginalized
and tempered BART Metropolis-Hastings transition matrices and their lazy counterparts, prove
reversibility, stationarity, irreducibility, and primitivity, and bridge to Markov kernels
and canonical Markov chain path laws. All results hold under standard Lean axioms.

## Main declarations

- `RegressionTree.IsGrowStep`, `RegressionTree.IsPruneStep`, `RegressionTree.IsChangeStep`,
  `RegressionTree.IsSwapStep`: structural single-step proposal move relations on
  `TreeStructure d B`, together with `IsGrowStep.numLeaves_eq`, `IsSwapStep.symm_of_properOn`,
  `IsSwapStep.splitFeatures_eq`, `IsPruneStep.splitFeatures_subset`, and reachability
  (`RegressionTree.reflTransGen_isGrowStep_from_trivial`,
  `RegressionTree.reflTransGen_isPruneStep_to_trivial`).
- `RegressionTree.growNeighbors`, `RegressionTree.pruneNeighbors`,
  `RegressionTree.changeNeighbors`, `RegressionTree.swapNeighbors`: neighbor finsets on
  `ProperTreeStructure d B` with membership characterizations and symmetry/duality lemmas.
- `RegressionTree.ProposalWeights`, `RegressionTree.ProposalWeights.uniform`,
  `RegressionTree.uniformNeighborMatrix`, `RegressionTree.singleTreeProposal`,
  `RegressionTree.ensembleProposal`: weighted mixture proposal matrices on single trees and
  `m`-tree ensembles, with row-stochasticity and strict positivity on proposal neighbors.
- `RegressionTree.bartMarginalLikelihood`, `RegressionTree.bartTemperedPosterior`,
  `RegressionTree.bartPosterior`, `RegressionTree.bartTransitionMatrix`,
  `RegressionTree.bartLazyTransitionMatrix`: marginalized and tempered BART posteriors,
  `r`-step-proposal Metropolis-Hastings transition matrices, and lazy chains, together with
  `isStochasticMatrix_bartTransitionMatrix`, `isReversibleMeasure_bartTransitionMatrix`,
  `isStationaryMeasure_bartTransitionMatrix`, `isStochasticMatrix_bartLazyTransitionMatrix`,
  `isReversibleMeasure_bartLazyTransitionMatrix`,
  `isStationaryMeasure_bartLazyTransitionMatrix`, `isIrreducible_bartTransitionMatrix`, and
  `isPrimitive_bartLazyTransitionMatrix`.
- `RegressionTree.toRowStochasticNNReal`, `RegressionTree.bartMarkovKernel`,
  `RegressionTree.bartChainLaw`: bridge from real row-stochastic transition matrices to
  Markov kernels and canonical path laws via `TauCeti.Probability.markovChainLaw`.
- `RegressionTree.exampleTreeTwoTwo_mem_growNeighbors_trivial`,
  `RegressionTree.trivial_mem_pruneNeighbors_exampleTreeTwoTwo`: concrete non-degenerate
  move witnesses on `Fin 2 → Fin 2`.
-/

public section

namespace RegressionTree

open scoped Matrix NNReal ENNReal

/-! ### Structural single-step move relations on regression trees -/

/-- Structural single-step `grow` move replacing one leaf of a regression tree by an internal
split node with two leaf children. -/
inductive IsGrowStep {d B : ℕ} : TreeStructure d B → TreeStructure d B → Prop
  | root (v : Fin d) (t : Fin B) : IsGrowStep .leaf (.node v t .leaf .leaf)
  | left {v : Fin d} {t : Fin B} {L L' R : TreeStructure d B} :
      IsGrowStep L L' → IsGrowStep (.node v t L R) (.node v t L' R)
  | right {v : Fin d} {t : Fin B} {L R R' : TreeStructure d B} :
      IsGrowStep R R' → IsGrowStep (.node v t L R) (.node v t L R')

/-- Structural single-step `prune` move collapsing a cherry internal node (whose two children
are leaves) into a single leaf, defined as the dual of `IsGrowStep`. -/
def IsPruneStep {d B : ℕ} (T T' : TreeStructure d B) : Prop :=
  IsGrowStep T' T

/-- Unapplied definitional unfolding lemma for `IsPruneStep`. -/
theorem isPruneStep_def {d B : ℕ} :
    (IsPruneStep (d := d) (B := B)) = fun T T' ↦ IsGrowStep T' T := by rfl

/-- Characterization of `IsPruneStep` as the reverse of `IsGrowStep`. -/
@[simp] theorem isPruneStep_iff {d B : ℕ} {T T' : TreeStructure d B} :
    IsPruneStep T T' ↔ IsGrowStep T' T := by rfl

/-- Structural single-step `change` move replacing the feature-threshold pair `(v, t)` at a
single internal node by a distinct pair `(v', t')`. -/
inductive IsChangeStep {d B : ℕ} : TreeStructure d B → TreeStructure d B → Prop
  | root (v v' : Fin d) (t t' : Fin B) (h : (v, t) ≠ (v', t'))
      (L R : TreeStructure d B) :
      IsChangeStep (.node v t L R) (.node v' t' L R)
  | left {v : Fin d} {t : Fin B} {L L' R : TreeStructure d B} :
      IsChangeStep L L' → IsChangeStep (.node v t L R) (.node v t L' R)
  | right {v : Fin d} {t : Fin B} {L R R' : TreeStructure d B} :
      IsChangeStep R R' → IsChangeStep (.node v t L R) (.node v t L R')

/-- Structural single-step Chipman-George-McCulloch `swap` move exchanging the split rule of
a parent internal node with that of its child (or both children when they share the same split
rule). -/
inductive IsSwapStep {d B : ℕ} : TreeStructure d B → TreeStructure d B → Prop
  | both (v v' : Fin d) (t t' : Fin B) (h : (v, t) ≠ (v', t'))
      (LL LR RL RR : TreeStructure d B) :
      IsSwapStep (.node v t (.node v' t' LL LR) (.node v' t' RL RR))
        (.node v' t' (.node v t LL LR) (.node v t RL RR))
  | leftChild (v v' : Fin d) (t t' : Fin B) (h : (v, t) ≠ (v', t'))
      (LL LR R : TreeStructure d B) (hnot : ¬ ∃ RL RR, R = .node v' t' RL RR) :
      IsSwapStep (.node v t (.node v' t' LL LR) R)
        (.node v' t' (.node v t LL LR) R)
  | rightChild (v v' : Fin d) (t t' : Fin B) (h : (v, t) ≠ (v', t'))
      (L RL RR : TreeStructure d B) (hnot : ¬ ∃ LL LR, L = .node v' t' LL LR) :
      IsSwapStep (.node v t L (.node v' t' RL RR))
        (.node v' t' L (.node v t RL RR))
  | left {v : Fin d} {t : Fin B} {L L' R : TreeStructure d B} :
      IsSwapStep L L' → IsSwapStep (.node v t L R) (.node v t L' R)
  | right {v : Fin d} {t : Fin B} {L R R' : TreeStructure d B} :
      IsSwapStep R R' → IsSwapStep (.node v t L R) (.node v t L R')

/-! ### Structural invariants of tree moves -/

/-- A grow step increases the leaf count by exactly one. -/
theorem IsGrowStep.numLeaves_eq {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsGrowStep T T') : T'.numLeaves = T.numLeaves + 1 := by
  induction h with
  | root => simp
  | left _ ih => simp only [TreeStructure.numLeaves_node]; omega
  | right _ ih => simp only [TreeStructure.numLeaves_node]; omega

/-- No regression tree is a grow neighbor of itself. -/
theorem IsGrowStep.ne {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsGrowStep T T') : T ≠ T' := by
  intro heq
  have hL := h.numLeaves_eq
  rw [heq] at hL
  omega

/-- A prune step decreases the leaf count by exactly one. -/
theorem IsPruneStep.numLeaves_eq {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsPruneStep T T') : T.numLeaves = T'.numLeaves + 1 :=
  IsGrowStep.numLeaves_eq h

/-- No regression tree is a prune neighbor of itself. -/
theorem IsPruneStep.ne {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsPruneStep T T') : T ≠ T' :=
  (IsGrowStep.ne h).symm

/-- A grow step can only enlarge the set of split features. -/
theorem IsGrowStep.splitFeatures_subset {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsGrowStep T T') : T.splitFeatures ⊆ T'.splitFeatures := by
  induction h with
  | root => simp
  | left _ ih =>
    intro x hx
    simp only [TreeStructure.splitFeatures_node, Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | hxL | hxR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ih hxL))
    · exact Or.inr (Or.inr hxR)
  | right _ ih =>
    intro x hx
    simp only [TreeStructure.splitFeatures_node, Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | hxL | hxR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hxL)
    · exact Or.inr (Or.inr (ih hxR))

/-- A prune step produces a subset of the original tree's split features. -/
theorem IsPruneStep.splitFeatures_subset {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsPruneStep T T') : T'.splitFeatures ⊆ T.splitFeatures :=
  IsGrowStep.splitFeatures_subset h

/-- The change-step relation is symmetric. -/
theorem IsChangeStep.symm {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsChangeStep T T') : IsChangeStep T' T := by
  induction h with
  | root v v' t t' hne L R => exact IsChangeStep.root v' v t' t hne.symm L R
  | left _ ih => exact IsChangeStep.left ih
  | right _ ih => exact IsChangeStep.right ih

/-- No regression tree is a change neighbor of itself. -/
theorem IsChangeStep.ne {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsChangeStep T T') : T ≠ T' := by
  induction h with
  | root v v' t t' hne _ _ =>
    intro heq
    have hvt := (TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq
    exact hne (Prod.ext hvt.1 hvt.2.1)
  | left _ ih =>
    intro heq
    exact ih ((TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq).2.2.1
  | right _ ih =>
    intro heq
    exact ih ((TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq).2.2.2

/-- A change step preserves the number of leaves. -/
theorem IsChangeStep.numLeaves_eq {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsChangeStep T T') : T'.numLeaves = T.numLeaves := by
  induction h with
  | root => simp
  | left _ ih => simp [ih]
  | right _ ih => simp [ih]

/-- No regression tree is a swap neighbor of itself. -/
theorem IsSwapStep.ne {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsSwapStep T T') : T ≠ T' := by
  induction h with
  | both v v' t t' hne _ _ _ _ =>
    intro heq
    have hvt := (TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq
    exact hne (Prod.ext hvt.1 hvt.2.1)
  | leftChild v v' t t' hne _ _ _ _ =>
    intro heq
    have hvt := (TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq
    exact hne (Prod.ext hvt.1 hvt.2.1)
  | rightChild v v' t t' hne _ _ _ _ =>
    intro heq
    have hvt := (TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq
    exact hne (Prod.ext hvt.1 hvt.2.1)
  | left _ ih =>
    intro heq
    exact ih ((TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq).2.2.1
  | right _ ih =>
    intro heq
    exact ih ((TreeStructure.node.injEq _ _ _ _ _ _ _ _).mp heq).2.2.2

/-- A swap step preserves the number of leaves. -/
theorem IsSwapStep.numLeaves_eq {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsSwapStep T T') : T'.numLeaves = T.numLeaves := by
  induction h with
  | both => simp
  | leftChild => simp
  | rightChild => simp
  | left _ ih => simp [ih]
  | right _ ih => simp [ih]

/-- A swap step preserves the set of active split features exactly. -/
theorem IsSwapStep.splitFeatures_eq {d B : ℕ} {T T' : TreeStructure d B}
    (h : IsSwapStep T T') : T'.splitFeatures = T.splitFeatures := by
  induction h with
  | both _ _ _ _ _ _ _ _ _ =>
    ext x
    simp only [TreeStructure.splitFeatures_node, Finset.mem_insert, Finset.mem_union]
    tauto
  | leftChild _ _ _ _ _ _ _ _ _ =>
    ext x
    simp only [TreeStructure.splitFeatures_node, Finset.mem_insert, Finset.mem_union]
    tauto
  | rightChild _ _ _ _ _ _ _ _ _ =>
    ext x
    simp only [TreeStructure.splitFeatures_node, Finset.mem_insert, Finset.mem_union]
    tauto
  | left _ ih => simp [ih]
  | right _ ih => simp [ih]

private theorem nonempty_of_properOn {d B : ℕ} {C : Set (Fin d → Fin B)}
    {T : TreeStructure d B} (h : T.ProperOn C) : C.Nonempty := by
  induction T generalizing C with
  | leaf =>
    rw [TreeStructure.properOn_leaf] at h
    exact h
  | node _ _ _ _ ihL _ =>
    rw [TreeStructure.properOn_node] at h
    obtain ⟨x, hx⟩ := ihL h.1
    exact ⟨x, hx.1⟩

private theorem not_exists_node_of_properOn_le {d B : ℕ} {C : Set (Fin d → Fin B)}
    {v : Fin d} {t : Fin B} {L : TreeStructure d B}
    (hL : L.ProperOn (C ∩ {x | x v ≤ t})) : ¬ ∃ LL LR, L = .node v t LL LR := by
  rintro ⟨LL, LR, rfl⟩
  rw [TreeStructure.properOn_node] at hL
  obtain ⟨x, ⟨_, hle⟩, hlt⟩ := nonempty_of_properOn hL.2
  exact not_lt_of_ge (show x v ≤ t from hle) (show t < x v from hlt)

private theorem not_exists_node_of_properOn_gt {d B : ℕ} {C : Set (Fin d → Fin B)}
    {v : Fin d} {t : Fin B} {R : TreeStructure d B}
    (hR : R.ProperOn (C ∩ {x | t < x v})) : ¬ ∃ RL RR, R = .node v t RL RR := by
  rintro ⟨RL, RR, rfl⟩
  rw [TreeStructure.properOn_node] at hR
  obtain ⟨x, ⟨_, hlt⟩, hle⟩ := nonempty_of_properOn hR.1
  exact not_lt_of_ge (show x v ≤ t from hle) (show t < x v from hlt)

/-- On trees that are proper on a region `C`, the swap-step relation is symmetric: no child of
a proper node `(v, t)` can itself split on `(v, t)` without producing an empty leaf cell. -/
theorem IsSwapStep.symm_of_properOn {d B : ℕ} {C : Set (Fin d → Fin B)}
    {T T' : TreeStructure d B} (hT : T.ProperOn C) (h : IsSwapStep T T') :
    IsSwapStep T' T := by
  induction h generalizing C with
  | both v v' t t' hne LL LR RL RR =>
    exact IsSwapStep.both v' v t' t hne.symm LL LR RL RR
  | leftChild v v' t t' hne LL LR R _ =>
    rw [TreeStructure.properOn_node] at hT
    exact IsSwapStep.leftChild v' v t' t hne.symm LL LR R
      (not_exists_node_of_properOn_gt hT.2)
  | rightChild v v' t t' hne L RL RR _ =>
    rw [TreeStructure.properOn_node] at hT
    exact IsSwapStep.rightChild v' v t' t hne.symm L RL RR
      (not_exists_node_of_properOn_le hT.1)
  | left _ ih =>
    rw [TreeStructure.properOn_node] at hT
    exact IsSwapStep.left (ih hT.1)
  | right _ ih =>
    rw [TreeStructure.properOn_node] at hT
    exact IsSwapStep.right (ih hT.2)

/-- Every non-leaf regression tree proper on a region `C` admits a proper prune step. -/
theorem exists_isPruneStep_of_properOn {d B : ℕ} {C : Set (Fin d → Fin B)}
    {T : TreeStructure d B} (hT : T.ProperOn C) (hleaf : T ≠ .leaf) :
    ∃ T' : TreeStructure d B, T'.ProperOn C ∧ IsPruneStep T T' := by
  induction T generalizing C with
  | leaf => exact absurd rfl hleaf
  | node v t L R ihL ihR =>
    by_cases hL : L = .leaf
    · by_cases hR : R = .leaf
      · subst hL hR
        refine ⟨.leaf, ?_, IsGrowStep.root v t⟩
        rw [TreeStructure.properOn_leaf]
        exact nonempty_of_properOn hT
      · rw [TreeStructure.properOn_node] at hT
        obtain ⟨R', hR'prop, hR'step⟩ := ihR hT.2 hR
        exact ⟨.node v t L R', (TreeStructure.properOn_node C v t L R').mpr ⟨hT.1, hR'prop⟩,
          IsGrowStep.right hR'step⟩
    · rw [TreeStructure.properOn_node] at hT
      obtain ⟨L', hL'prop, hL'step⟩ := ihL hT.1 hL
      exact ⟨.node v t L' R, (TreeStructure.properOn_node C v t L' R).mpr ⟨hL'prop, hT.2⟩,
        IsGrowStep.left hL'step⟩

/-- Every non-trivial proper regression tree admits a proper prune neighbor. -/
theorem exists_pruneStep_of_ne_trivial {d B : ℕ} [NeZero B]
    {T : ProperTreeStructure d B} (hT : T ≠ ProperTreeStructure.trivial) :
    ∃ T' : ProperTreeStructure d B, IsPruneStep T.val T'.val := by
  have hleaf : T.val ≠ .leaf := by
    intro h
    exact hT (Subtype.ext (h.trans ProperTreeStructure.trivial_val.symm))
  obtain ⟨T', hprop, hstep⟩ :=
    exists_isPruneStep_of_properOn ((TreeStructure.proper_def T.val).mp T.property) hleaf
  exact ⟨⟨T', (TreeStructure.proper_def T').mpr hprop⟩, hstep⟩

private theorem reflTransGen_isPruneStep_to_trivial_aux {d B : ℕ} [NeZero B] :
    ∀ n (T : ProperTreeStructure d B), T.val.numLeaves ≤ n →
      Relation.ReflTransGen (fun A C : ProperTreeStructure d B ↦ IsPruneStep A.val C.val)
        T ProperTreeStructure.trivial
  | 0, T, hle => by
    have hpos := T.val.numLeaves_pos
    omega
  | n + 1, T, hle => by
    by_cases hT : T = ProperTreeStructure.trivial
    · subst hT
      exact Relation.ReflTransGen.refl
    · obtain ⟨T', hstep⟩ := exists_pruneStep_of_ne_trivial hT
      have hnum : T'.val.numLeaves ≤ n := by
        have h := hstep.numLeaves_eq
        omega
      exact Relation.ReflTransGen.head hstep
        (reflTransGen_isPruneStep_to_trivial_aux n T' hnum)

private theorem reflTransGen_swap_rel {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen (fun x y ↦ r y x) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih

/-- Every proper regression tree reduces to the trivial single-leaf tree by a finite sequence
of proper prune steps. -/
theorem reflTransGen_isPruneStep_to_trivial {d B : ℕ} [NeZero B]
    (T : ProperTreeStructure d B) :
    Relation.ReflTransGen (fun A C : ProperTreeStructure d B ↦ IsPruneStep A.val C.val)
      T ProperTreeStructure.trivial :=
  reflTransGen_isPruneStep_to_trivial_aux T.val.numLeaves T le_rfl

/-- Every proper regression tree is reachable from the trivial single-leaf tree by a finite
sequence of proper grow steps. -/
theorem reflTransGen_isGrowStep_from_trivial {d B : ℕ} [NeZero B]
    (T : ProperTreeStructure d B) :
    Relation.ReflTransGen (fun A C : ProperTreeStructure d B ↦ IsGrowStep A.val C.val)
      ProperTreeStructure.trivial T :=
  reflTransGen_swap_rel (reflTransGen_isPruneStep_to_trivial T)

/-! ### Proposal neighbor finsets on proper regression trees -/

/-- The finite set of proper grow neighbors of a proper regression tree `T`. -/
noncomputable def growNeighbors {d B : ℕ} (T : ProperTreeStructure d B) :
    Finset (ProperTreeStructure d B) :=
  @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsGrowStep T.val T'.val)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding lemma for `growNeighbors`. -/
theorem growNeighbors_def {d B : ℕ} (T : ProperTreeStructure d B) :
    growNeighbors T =
      @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsGrowStep T.val T'.val)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `growNeighbors T` is equivalent to `IsGrowStep T.val T'.val`. -/
@[simp] theorem mem_growNeighbors_iff {d B : ℕ} {T T' : ProperTreeStructure d B} :
    T' ∈ growNeighbors T ↔ IsGrowStep T.val T'.val := by
  simp [growNeighbors]

/-- The finite set of proper prune neighbors of a proper regression tree `T`. -/
noncomputable def pruneNeighbors {d B : ℕ} (T : ProperTreeStructure d B) :
    Finset (ProperTreeStructure d B) :=
  @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsPruneStep T.val T'.val)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding lemma for `pruneNeighbors`. -/
theorem pruneNeighbors_def {d B : ℕ} (T : ProperTreeStructure d B) :
    pruneNeighbors T =
      @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsPruneStep T.val T'.val)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `pruneNeighbors T` is equivalent to `IsPruneStep T.val T'.val`. -/
@[simp] theorem mem_pruneNeighbors_iff {d B : ℕ} {T T' : ProperTreeStructure d B} :
    T' ∈ pruneNeighbors T ↔ IsPruneStep T.val T'.val := by
  simp [pruneNeighbors]

/-- The finite set of proper change neighbors of a proper regression tree `T`. -/
noncomputable def changeNeighbors {d B : ℕ} (T : ProperTreeStructure d B) :
    Finset (ProperTreeStructure d B) :=
  @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsChangeStep T.val T'.val)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding lemma for `changeNeighbors`. -/
theorem changeNeighbors_def {d B : ℕ} (T : ProperTreeStructure d B) :
    changeNeighbors T =
      @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsChangeStep T.val T'.val)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `changeNeighbors T` is equivalent to `IsChangeStep T.val T'.val`. -/
@[simp] theorem mem_changeNeighbors_iff {d B : ℕ} {T T' : ProperTreeStructure d B} :
    T' ∈ changeNeighbors T ↔ IsChangeStep T.val T'.val := by
  simp [changeNeighbors]

/-- The finite set of proper swap neighbors of a proper regression tree `T`. -/
noncomputable def swapNeighbors {d B : ℕ} (T : ProperTreeStructure d B) :
    Finset (ProperTreeStructure d B) :=
  @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsSwapStep T.val T'.val)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding lemma for `swapNeighbors`. -/
theorem swapNeighbors_def {d B : ℕ} (T : ProperTreeStructure d B) :
    swapNeighbors T =
      @Finset.filter (ProperTreeStructure d B) (fun T' ↦ IsSwapStep T.val T'.val)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `swapNeighbors T` is equivalent to `IsSwapStep T.val T'.val`. -/
@[simp] theorem mem_swapNeighbors_iff {d B : ℕ} {T T' : ProperTreeStructure d B} :
    T' ∈ swapNeighbors T ↔ IsSwapStep T.val T'.val := by
  simp [swapNeighbors]

/-- Exact grow-prune duality on proper tree neighbor sets. -/
theorem mem_growNeighbors_iff_mem_pruneNeighbors {d B : ℕ}
    {T T' : ProperTreeStructure d B} :
    T' ∈ growNeighbors T ↔ T ∈ pruneNeighbors T' := by
  simp [isPruneStep_iff]

/-- Symmetry of change neighbor membership on proper regression trees. -/
theorem mem_changeNeighbors_comm {d B : ℕ} {T T' : ProperTreeStructure d B} :
    T' ∈ changeNeighbors T ↔ T ∈ changeNeighbors T' := by
  simp only [mem_changeNeighbors_iff]
  exact ⟨IsChangeStep.symm, IsChangeStep.symm⟩

/-- Symmetry of swap neighbor membership on proper regression trees. -/
theorem mem_swapNeighbors_comm {d B : ℕ} {T T' : ProperTreeStructure d B} :
    T' ∈ swapNeighbors T ↔ T ∈ swapNeighbors T' := by
  simp only [mem_swapNeighbors_iff]
  exact ⟨fun h ↦ h.symm_of_properOn ((TreeStructure.proper_def T.val).mp T.property),
    fun h ↦ h.symm_of_properOn ((TreeStructure.proper_def T'.val).mp T'.property)⟩

/-! ### Proposal weights and single-tree / ensemble proposal transition matrices -/

/-- Nonnegative mixture weights for the five BART single-tree proposal move types:
`grow`, `prune`, `change`, `swap`, and a trivial `stay` move. -/
structure ProposalWeights where
  /-- Probability of proposing a `grow` move. -/
  growWeight : ℝ
  /-- Probability of proposing a `prune` move. -/
  pruneWeight : ℝ
  /-- Probability of proposing a `change` move. -/
  changeWeight : ℝ
  /-- Probability of proposing a `swap` move. -/
  swapWeight : ℝ
  /-- Probability of staying at the current tree without modification. -/
  stayWeight : ℝ
  /-- Nonnegativity of `growWeight`. -/
  growWeight_nonneg : 0 ≤ growWeight
  /-- Nonnegativity of `pruneWeight`. -/
  pruneWeight_nonneg : 0 ≤ pruneWeight
  /-- Nonnegativity of `changeWeight`. -/
  changeWeight_nonneg : 0 ≤ changeWeight
  /-- Nonnegativity of `swapWeight`. -/
  swapWeight_nonneg : 0 ≤ swapWeight
  /-- Nonnegativity of `stayWeight`. -/
  stayWeight_nonneg : 0 ≤ stayWeight
  /-- The five proposal weights form a probability simplex vector. -/
  sum_eq_one : growWeight + pruneWeight + changeWeight + swapWeight + stayWeight = 1

/-- Uniform weights `(1/4, 1/4, 1/4, 1/4, 0)` across the four structural BART moves. -/
noncomputable def ProposalWeights.uniform : ProposalWeights where
  growWeight := 1 / 4
  pruneWeight := 1 / 4
  changeWeight := 1 / 4
  swapWeight := 1 / 4
  stayWeight := 0
  growWeight_nonneg := by norm_num
  pruneWeight_nonneg := by norm_num
  changeWeight_nonneg := by norm_num
  swapWeight_nonneg := by norm_num
  stayWeight_nonneg := le_rfl
  sum_eq_one := by norm_num

/-- Definitional unfolding of `ProposalWeights.uniform.growWeight`. -/
@[simp] theorem ProposalWeights.uniform_growWeight :
    ProposalWeights.uniform.growWeight = 1 / 4 := by rfl

/-- Definitional unfolding of `ProposalWeights.uniform.pruneWeight`. -/
@[simp] theorem ProposalWeights.uniform_pruneWeight :
    ProposalWeights.uniform.pruneWeight = 1 / 4 := by rfl

/-- Definitional unfolding of `ProposalWeights.uniform.changeWeight`. -/
@[simp] theorem ProposalWeights.uniform_changeWeight :
    ProposalWeights.uniform.changeWeight = 1 / 4 := by rfl

/-- Definitional unfolding of `ProposalWeights.uniform.swapWeight`. -/
@[simp] theorem ProposalWeights.uniform_swapWeight :
    ProposalWeights.uniform.swapWeight = 1 / 4 := by rfl

/-- Definitional unfolding of `ProposalWeights.uniform.stayWeight`. -/
@[simp] theorem ProposalWeights.uniform_stayWeight :
    ProposalWeights.uniform.stayWeight = 0 := by rfl

/-- Uniform transition matrix over a finite neighbor-set map `N : S → Finset S`, defaulting to
the self-loop `x ↦ x` whenever `N x` is empty. -/
noncomputable def uniformNeighborMatrix {S : Type*} [DecidableEq S]
    (N : S → Finset S) : Matrix S S ℝ :=
  Matrix.of fun x y ↦
    if (N x).Nonempty then
      if y ∈ N x then ((N x).card : ℝ)⁻¹ else 0
    else
      if x = y then 1 else 0

/-- Definitional unfolding lemma for `uniformNeighborMatrix`. -/
theorem uniformNeighborMatrix_def {S : Type*} [DecidableEq S]
    (N : S → Finset S) :
    uniformNeighborMatrix N = Matrix.of fun x y ↦
      if (N x).Nonempty then
        if y ∈ N x then ((N x).card : ℝ)⁻¹ else 0
      else
        if x = y then 1 else 0 := by rfl

/-- Entrywise formula for `uniformNeighborMatrix`. -/
@[simp] theorem uniformNeighborMatrix_apply {S : Type*} [DecidableEq S]
    (N : S → Finset S) (x y : S) :
    uniformNeighborMatrix N x y =
      if (N x).Nonempty then
        if y ∈ N x then ((N x).card : ℝ)⁻¹ else 0
      else
        if x = y then 1 else 0 := by rfl

/-- Every entry of `uniformNeighborMatrix N` is nonnegative. -/
theorem uniformNeighborMatrix_nonneg {S : Type*} [DecidableEq S]
    (N : S → Finset S) (x y : S) : 0 ≤ uniformNeighborMatrix N x y := by
  simp only [uniformNeighborMatrix_apply]
  split_ifs <;> positivity

/-- Every row of `uniformNeighborMatrix N` sums to `1`. -/
theorem uniformNeighborMatrix_row_sum {S : Type*} [Fintype S] [DecidableEq S]
    (N : S → Finset S) (x : S) : ∑ y : S, uniformNeighborMatrix N x y = 1 := by
  simp only [uniformNeighborMatrix_apply]
  by_cases hne : (N x).Nonempty
  · simp only [hne, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : ((N x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    exact mul_inv_cancel₀ hcard
  · simp [hne]

/-- `uniformNeighborMatrix N` is a row-stochastic matrix. -/
theorem uniformNeighborMatrix_mem_rowStochastic {S : Type*} [Fintype S] [DecidableEq S]
    (N : S → Finset S) : uniformNeighborMatrix N ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨uniformNeighborMatrix_nonneg N, ?_⟩
  ext x
  simpa [Matrix.mulVec, dotProduct] using uniformNeighborMatrix_row_sum N x

/-- Any member `y ∈ N x` receives strictly positive transition probability under
`uniformNeighborMatrix N`. -/
theorem uniformNeighborMatrix_apply_pos_of_mem {S : Type*} [DecidableEq S]
    {N : S → Finset S} {x y : S} (hy : y ∈ N x) :
    0 < uniformNeighborMatrix N x y := by
  have hne : (N x).Nonempty := ⟨y, hy⟩
  simp only [uniformNeighborMatrix_apply, hne, ↓reduceIte, hy]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))

/-- Any off-diagonal state `y ∉ N x` receives zero transition probability under
`uniformNeighborMatrix N`. -/
theorem uniformNeighborMatrix_apply_eq_zero_of_notMem {S : Type*} [DecidableEq S]
    {N : S → Finset S} {x y : S} (hxy : x ≠ y) (hy : y ∉ N x) :
    uniformNeighborMatrix N x y = 0 := by
  by_cases hne : (N x).Nonempty <;> simp [uniformNeighborMatrix_apply, hne, hy, hxy]

/-- Single-tree BART proposal matrix combining `grow`, `prune`, `change`, `swap`, and `stay`
moves according to `w`. -/
noncomputable def singleTreeProposal {d B : ℕ} (w : ProposalWeights) :
    Matrix (ProperTreeStructure d B) (ProperTreeStructure d B) ℝ :=
  w.growWeight • uniformNeighborMatrix growNeighbors +
    w.pruneWeight • uniformNeighborMatrix pruneNeighbors +
    w.changeWeight • uniformNeighborMatrix changeNeighbors +
    w.swapWeight • uniformNeighborMatrix swapNeighbors +
    w.stayWeight • (1 : Matrix (ProperTreeStructure d B) (ProperTreeStructure d B) ℝ)

/-- Definitional unfolding lemma for `singleTreeProposal`. -/
theorem singleTreeProposal_def {d B : ℕ} (w : ProposalWeights) :
    singleTreeProposal (d := d) (B := B) w =
      w.growWeight • uniformNeighborMatrix growNeighbors +
        w.pruneWeight • uniformNeighborMatrix pruneNeighbors +
        w.changeWeight • uniformNeighborMatrix changeNeighbors +
        w.swapWeight • uniformNeighborMatrix swapNeighbors +
        w.stayWeight • (1 : Matrix (ProperTreeStructure d B) (ProperTreeStructure d B) ℝ) := by
  rfl

/-- Entrywise expansion of `singleTreeProposal`. -/
theorem singleTreeProposal_apply {d B : ℕ} (w : ProposalWeights)
    (T T' : ProperTreeStructure d B) :
    singleTreeProposal w T T' =
      w.growWeight * uniformNeighborMatrix growNeighbors T T' +
        w.pruneWeight * uniformNeighborMatrix pruneNeighbors T T' +
        w.changeWeight * uniformNeighborMatrix changeNeighbors T T' +
        w.swapWeight * uniformNeighborMatrix swapNeighbors T T' +
        w.stayWeight * (if T = T' then 1 else 0) := by
  simp [singleTreeProposal, Matrix.one_apply]

private theorem singleTreeProposal_terms_nonneg {d B : ℕ} (w : ProposalWeights)
    (T T' : ProperTreeStructure d B) :
    0 ≤ w.growWeight * uniformNeighborMatrix growNeighbors T T' ∧
      0 ≤ w.pruneWeight * uniformNeighborMatrix pruneNeighbors T T' ∧
      0 ≤ w.changeWeight * uniformNeighborMatrix changeNeighbors T T' ∧
      0 ≤ w.swapWeight * uniformNeighborMatrix swapNeighbors T T' ∧
      0 ≤ w.stayWeight * (if T = T' then (1 : ℝ) else 0) := by
  refine ⟨mul_nonneg w.growWeight_nonneg (uniformNeighborMatrix_nonneg _ _ _),
    mul_nonneg w.pruneWeight_nonneg (uniformNeighborMatrix_nonneg _ _ _),
    mul_nonneg w.changeWeight_nonneg (uniformNeighborMatrix_nonneg _ _ _),
    mul_nonneg w.swapWeight_nonneg (uniformNeighborMatrix_nonneg _ _ _), ?_⟩
  split_ifs
  · exact mul_nonneg w.stayWeight_nonneg zero_le_one
  · simp

/-- Every entry of `singleTreeProposal w` is nonnegative. -/
theorem singleTreeProposal_nonneg {d B : ℕ} (w : ProposalWeights)
    (T T' : ProperTreeStructure d B) : 0 ≤ singleTreeProposal w T T' := by
  rw [singleTreeProposal_apply]
  obtain ⟨h1, h2, h3, h4, h5⟩ := singleTreeProposal_terms_nonneg w T T'
  linarith

/-- The single-tree BART proposal matrix is row-stochastic. -/
theorem singleTreeProposal_mem_rowStochastic {d B : ℕ} (w : ProposalWeights) :
    singleTreeProposal (d := d) (B := B) w ∈
      Matrix.rowStochastic ℝ (ProperTreeStructure d B) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨singleTreeProposal_nonneg w, ?_⟩
  ext T
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, singleTreeProposal_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum, uniformNeighborMatrix_row_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith [w.sum_eq_one]

/-- A grow neighbor receives strictly positive single-tree proposal probability whenever
`0 < w.growWeight`. -/
theorem singleTreeProposal_pos_of_grow {d B : ℕ} {w : ProposalWeights}
    (hw : 0 < w.growWeight) {T T' : ProperTreeStructure d B} (h : T' ∈ growNeighbors T) :
    0 < singleTreeProposal w T T' := by
  rw [singleTreeProposal_apply]
  have h1 := mul_pos hw (uniformNeighborMatrix_apply_pos_of_mem h)
  obtain ⟨_, h2, h3, h4, h5⟩ := singleTreeProposal_terms_nonneg w T T'
  linarith

/-- A prune neighbor receives strictly positive single-tree proposal probability whenever
`0 < w.pruneWeight`. -/
theorem singleTreeProposal_pos_of_prune {d B : ℕ} {w : ProposalWeights}
    (hw : 0 < w.pruneWeight) {T T' : ProperTreeStructure d B} (h : T' ∈ pruneNeighbors T) :
    0 < singleTreeProposal w T T' := by
  rw [singleTreeProposal_apply]
  have h2 := mul_pos hw (uniformNeighborMatrix_apply_pos_of_mem h)
  obtain ⟨h1, _, h3, h4, h5⟩ := singleTreeProposal_terms_nonneg w T T'
  linarith

/-- A change neighbor receives strictly positive single-tree proposal probability whenever
`0 < w.changeWeight`. -/
theorem singleTreeProposal_pos_of_change {d B : ℕ} {w : ProposalWeights}
    (hw : 0 < w.changeWeight) {T T' : ProperTreeStructure d B} (h : T' ∈ changeNeighbors T) :
    0 < singleTreeProposal w T T' := by
  rw [singleTreeProposal_apply]
  have h3 := mul_pos hw (uniformNeighborMatrix_apply_pos_of_mem h)
  obtain ⟨h1, h2, _, h4, h5⟩ := singleTreeProposal_terms_nonneg w T T'
  linarith

/-- A swap neighbor receives strictly positive single-tree proposal probability whenever
`0 < w.swapWeight`. -/
theorem singleTreeProposal_pos_of_swap {d B : ℕ} {w : ProposalWeights}
    (hw : 0 < w.swapWeight) {T T' : ProperTreeStructure d B} (h : T' ∈ swapNeighbors T) :
    0 < singleTreeProposal w T T' := by
  rw [singleTreeProposal_apply]
  have h4 := mul_pos hw (uniformNeighborMatrix_apply_pos_of_mem h)
  obtain ⟨h1, h2, h3, _, h5⟩ := singleTreeProposal_terms_nonneg w T T'
  linarith

/-- Single-coordinate BART ensemble proposal matrix: pick one of the `m` trees uniformly at
random and apply `singleTreeProposal w` to that coordinate while holding the other `m - 1`
trees fixed. -/
noncomputable def ensembleProposal {d B : ℕ} (m : ℕ) (w : ProposalWeights) :
    Matrix (TreeStructureEnsemble d B m) (TreeStructureEnsemble d B m) ℝ :=
  Matrix.of fun E E' ↦
    (m : ℝ)⁻¹ * ∑ k : Fin m,
      if (∀ j : Fin m, j ≠ k → E' j = E j) then singleTreeProposal w (E k) (E' k) else 0

/-- Definitional unfolding lemma for `ensembleProposal`. -/
theorem ensembleProposal_def {d B : ℕ} (m : ℕ) (w : ProposalWeights) :
    ensembleProposal (d := d) (B := B) m w =
      Matrix.of fun E E' ↦
        (m : ℝ)⁻¹ * ∑ k : Fin m,
          if (∀ j : Fin m, j ≠ k → E' j = E j) then
            singleTreeProposal w (E k) (E' k)
          else 0 := by rfl

/-- Entrywise formula for `ensembleProposal`. -/
@[simp] theorem ensembleProposal_apply {d B : ℕ} (m : ℕ) (w : ProposalWeights)
    (E E' : TreeStructureEnsemble d B m) :
    ensembleProposal m w E E' =
      (m : ℝ)⁻¹ * ∑ k : Fin m,
        if (∀ j : Fin m, j ≠ k → E' j = E j) then
          singleTreeProposal w (E k) (E' k)
        else 0 := by rfl

/-- Every entry of `ensembleProposal m w` is nonnegative. -/
theorem ensembleProposal_nonneg {d B : ℕ} (m : ℕ) (w : ProposalWeights)
    (E E' : TreeStructureEnsemble d B m) : 0 ≤ ensembleProposal m w E E' := by
  rw [ensembleProposal_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact singleTreeProposal_nonneg w _ _
  · exact le_rfl

private theorem sum_coord_update_singleTreeProposal {d B m : ℕ} (w : ProposalWeights)
    (E : TreeStructureEnsemble d B m) (k : Fin m) :
    (∑ E' : TreeStructureEnsemble d B m,
      if (∀ j : Fin m, j ≠ k → E' j = E j) then singleTreeProposal w (E k) (E' k) else 0) =
      1 := by
  rw [← Finset.sum_filter]
  have hbij :
      (∑ E' ∈ Finset.univ.filter (fun E' : TreeStructureEnsemble d B m ↦
          ∀ j : Fin m, j ≠ k → E' j = E j), singleTreeProposal w (E k) (E' k)) =
        ∑ T : ProperTreeStructure d B, singleTreeProposal w (E k) T := by
    refine Finset.sum_nbij (fun E' ↦ E' k) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro E₁ h₁ E₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).2
      have h₂' := (Finset.mem_filter.mp h₂).2
      funext j
      by_cases hj : j = k
      · subst hj; exact heq
      · rw [h₁' j hj, h₂' j hj]
    · intro T _
      refine ⟨Function.update E k T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro j hj; exact Function.update_of_ne hj T E
      · exact Function.update_self k T E
    · intro _ _; rfl
  rw [hbij]
  have hrow := (Matrix.mem_rowStochastic.mp (singleTreeProposal_mem_rowStochastic (d := d)
    (B := B) w)).2
  simpa [Matrix.mulVec, dotProduct] using congr_fun hrow (E k)

/-- The ensemble BART proposal matrix is row-stochastic whenever `0 < m`. -/
theorem ensembleProposal_mem_rowStochastic {d B m : ℕ} (hm : 0 < m) (w : ProposalWeights) :
    ensembleProposal (d := d) (B := B) m w ∈
      Matrix.rowStochastic ℝ (TreeStructureEnsemble d B m) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨ensembleProposal_nonneg m w, ?_⟩
  ext E
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, ensembleProposal_apply,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_coord_update_singleTreeProposal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')

/-- Updating a single ensemble coordinate `k` to a tree `T'` with positive single-tree proposal
probability yields a strictly positive ensemble proposal entry whenever `0 < m`. -/
theorem ensembleProposal_update_pos {d B m : ℕ} (hm : 0 < m) {w : ProposalWeights}
    (E : TreeStructureEnsemble d B m) (k : Fin m) (T' : ProperTreeStructure d B)
    (hpos : 0 < singleTreeProposal w (E k) T') :
    0 < ensembleProposal m w E (Function.update E k T') := by
  rw [ensembleProposal_apply]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) ?_
  have hterm :
      0 < (if (∀ j : Fin m, j ≠ k → Function.update E k T' j = E j) then
        singleTreeProposal w (E k) (Function.update E k T' k) else 0) := by
    split_ifs with h
    · simpa [Function.update_self] using hpos
    · exact absurd (fun j hj ↦ by simp [hj]) h
  refine lt_of_lt_of_le hterm ?_
  refine Finset.single_le_sum (f := fun k' : Fin m ↦
    if (∀ j : Fin m, j ≠ k' → Function.update E k T' j = E j) then
      singleTreeProposal w (E k') (Function.update E k T' k') else 0) ?_ (Finset.mem_univ k)
  intro k' _
  split_ifs
  · exact singleTreeProposal_nonneg w _ _
  · exact le_rfl

/-! ### Marginalized and tempered BART posterior and Metropolis-Hastings transitions -/

section BartPosteriorAndTransitions

variable {d B m n : ℕ}

/-- Marginal likelihood of a tree structure ensemble `E` under the isotropic Gaussian-linear
BART model with observation variance `σsq` and leaf-precision ratio `lam`. -/
noncomputable def bartMarginalLikelihood (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) : ℝ :=
  ProbabilityTheory.isotropicBayesLinearMarginalLikelihood (E.designMatrix X) σsq lam y

/-- Definitional unfolding lemma for `bartMarginalLikelihood`. -/
theorem bartMarginalLikelihood_def (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) :
    bartMarginalLikelihood E X y σsq lam =
      ProbabilityTheory.isotropicBayesLinearMarginalLikelihood
        (E.designMatrix X) σsq lam y := by rfl

/-- The marginalized BART likelihood is strictly positive whenever `0 < σsq` and `0 < lam`. -/
theorem bartMarginalLikelihood_pos (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) :
    0 < bartMarginalLikelihood E X y σsq lam :=
  ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_pos _ hσ hlam y

/-- Tempered BART posterior distribution at inverse temperature `1 / T` over finite tree
structure ensembles. -/
noncomputable def bartTemperedPosterior (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam T : ℝ) :
    TreeStructureEnsemble d B m → ℝ :=
  ProbabilityTheory.finiteTemperedPosterior prior
    (fun E ↦ bartMarginalLikelihood E X y σsq lam) T

/-- Unapplied definitional unfolding lemma for `bartTemperedPosterior`. -/
theorem bartTemperedPosterior_def (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam T : ℝ) :
    bartTemperedPosterior prior X y σsq lam T =
      ProbabilityTheory.finiteTemperedPosterior prior
        (fun E ↦ bartMarginalLikelihood E X y σsq lam) T := by rfl

/-- Pointwise evaluation formula for `bartTemperedPosterior`. -/
@[simp] theorem bartTemperedPosterior_apply (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam T : ℝ)
    (E : TreeStructureEnsemble d B m) :
    bartTemperedPosterior prior X y σsq lam T E =
      ProbabilityTheory.finiteTemperedPosterior prior
        (fun E' ↦ bartMarginalLikelihood E' X y σsq lam) T E := by rfl

/-- Untempered BART posterior distribution over finite tree structure ensembles. -/
noncomputable def bartPosterior (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) :
    TreeStructureEnsemble d B m → ℝ :=
  ProbabilityTheory.finiteBayesPosterior prior
    (fun E ↦ bartMarginalLikelihood E X y σsq lam)

/-- Unapplied definitional unfolding lemma for `bartPosterior`. -/
theorem bartPosterior_def (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) :
    bartPosterior prior X y σsq lam =
      ProbabilityTheory.finiteBayesPosterior prior
        (fun E ↦ bartMarginalLikelihood E X y σsq lam) := by rfl

/-- Pointwise evaluation formula for `bartPosterior`. -/
@[simp] theorem bartPosterior_apply (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ)
    (E : TreeStructureEnsemble d B m) :
    bartPosterior prior X y σsq lam E =
      ProbabilityTheory.finiteBayesPosterior prior
        (fun E' ↦ bartMarginalLikelihood E' X y σsq lam) E := by rfl

/-- At temperature `T = 1`, `bartTemperedPosterior` agrees identically with `bartPosterior`. -/
theorem bartTemperedPosterior_one (prior : TreeStructureEnsemble d B m → ℝ)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) :
    bartTemperedPosterior prior X y σsq lam 1 = bartPosterior prior X y σsq lam :=
  ProbabilityTheory.finiteTemperedPosterior_one prior _

/-- Every ensemble receives strictly positive tempered BART posterior mass under a strictly
positive prior and positive variances. -/
theorem bartTemperedPosterior_pos {prior : TreeStructureEnsemble d B m → ℝ}
    (hprior : ∀ E, 0 < prior E) (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ)
    (E : TreeStructureEnsemble d B m) :
    0 < bartTemperedPosterior prior X y σsq lam T E :=
  ProbabilityTheory.finiteTemperedPosterior_pos hprior
    (fun E' ↦ bartMarginalLikelihood_pos E' X y hσ hlam) T E

/-- The tempered BART posterior is a probability distribution whenever `B ≠ 0`, the prior is
strictly positive, and `σsq, lam > 0`. -/
theorem isProbDist_bartTemperedPosterior [NeZero B]
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ) :
    ProbabilityTheory.IsProbDist (bartTemperedPosterior prior X y σsq lam T) :=
  ProbabilityTheory.isProbDist_finiteTemperedPosterior_of_pos hprior
    (fun E' ↦ bartMarginalLikelihood_pos E' X y hσ hlam) T

/-- The `r`-step-proposal Metropolis-Hastings transition matrix targeting the tempered BART
posterior `bartTemperedPosterior prior X y σsq lam T`. -/
noncomputable def bartTransitionMatrix (w : ProposalWeights)
    (prior : TreeStructureEnsemble d B m → ℝ) (X : Fin n → Fin d → Fin B)
    (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) (r : ℕ) (T : ℝ) :
    Matrix (TreeStructureEnsemble d B m) (TreeStructureEnsemble d B m) ℝ :=
  Matrix.metropolisHastings (ensembleProposal m w ^ r)
    (bartTemperedPosterior prior X y σsq lam T)

/-- Definitional unfolding lemma for `bartTransitionMatrix`. -/
theorem bartTransitionMatrix_def (w : ProposalWeights)
    (prior : TreeStructureEnsemble d B m → ℝ) (X : Fin n → Fin d → Fin B)
    (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) (r : ℕ) (T : ℝ) :
    bartTransitionMatrix w prior X y σsq lam r T =
      Matrix.metropolisHastings (ensembleProposal m w ^ r)
        (bartTemperedPosterior prior X y σsq lam T) := by rfl

/-- The lazy BART Metropolis-Hastings transition matrix `(1 / 2) • (I + P)`. -/
noncomputable def bartLazyTransitionMatrix (w : ProposalWeights)
    (prior : TreeStructureEnsemble d B m → ℝ) (X : Fin n → Fin d → Fin B)
    (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) (r : ℕ) (T : ℝ) :
    Matrix (TreeStructureEnsemble d B m) (TreeStructureEnsemble d B m) ℝ :=
  (bartTransitionMatrix w prior X y σsq lam r T).lazyChain

/-- Definitional unfolding lemma for `bartLazyTransitionMatrix`. -/
theorem bartLazyTransitionMatrix_def (w : ProposalWeights)
    (prior : TreeStructureEnsemble d B m → ℝ) (X : Fin n → Fin d → Fin B)
    (y : EuclideanSpace ℝ (Fin n)) (σsq lam : ℝ) (r : ℕ) (T : ℝ) :
    bartLazyTransitionMatrix w prior X y σsq lam r T =
      (bartTransitionMatrix w prior X y σsq lam r T).lazyChain := by rfl

/-- The BART Metropolis-Hastings transition matrix belongs to `Matrix.rowStochastic`. -/
theorem bartTransitionMatrix_mem_rowStochastic (hm : 0 < m) (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    bartTransitionMatrix w prior X y σsq lam r T ∈
      Matrix.rowStochastic ℝ (TreeStructureEnsemble d B m) := by
  rw [bartTransitionMatrix_def]
  exact Matrix.metropolisHastings_mem_rowStochastic
    (Submonoid.pow_mem (Matrix.rowStochastic ℝ _) (ensembleProposal_mem_rowStochastic hm w) r)
    (bartTemperedPosterior_pos hprior X y hσ hlam T)

/-- The BART Metropolis-Hastings transition matrix is stochastic. -/
theorem isStochasticMatrix_bartTransitionMatrix (hm : 0 < m) (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    ProbabilityTheory.IsStochasticMatrix (bartTransitionMatrix w prior X y σsq lam r T) :=
  (ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic _).mpr
    (bartTransitionMatrix_mem_rowStochastic hm w hprior X y hσ hlam r T)

/-- The BART Metropolis-Hastings chain satisfies detailed balance with respect to the tempered
BART posterior. -/
theorem isReversibleMeasure_bartTransitionMatrix (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    ProbabilityTheory.IsReversibleMeasure
      (bartTransitionMatrix w prior X y σsq lam r T)
      (bartTemperedPosterior prior X y σsq lam T) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff, bartTransitionMatrix_def]
  exact Matrix.mul_metropolisHastings_comm _ (bartTemperedPosterior_pos hprior X y hσ hlam T)

/-- The tempered BART posterior is stationary for `bartTransitionMatrix`. -/
theorem isStationaryMeasure_bartTransitionMatrix (hm : 0 < m) (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    ProbabilityTheory.IsStationaryMeasure
      (bartTransitionMatrix w prior X y σsq lam r T)
      (bartTemperedPosterior prior X y σsq lam T) :=
  (isReversibleMeasure_bartTransitionMatrix w hprior X y hσ hlam r T).isStationaryMeasure
    (isStochasticMatrix_bartTransitionMatrix hm w hprior X y hσ hlam r T)

/-- The lazy BART Metropolis-Hastings transition matrix is stochastic. -/
theorem isStochasticMatrix_bartLazyTransitionMatrix (hm : 0 < m) (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    ProbabilityTheory.IsStochasticMatrix
      (bartLazyTransitionMatrix w prior X y σsq lam r T) := by
  rw [bartLazyTransitionMatrix_def]
  exact Matrix.isStochasticMatrix_lazyChain
    (isStochasticMatrix_bartTransitionMatrix hm w hprior X y hσ hlam r T)

/-- The lazy BART Metropolis-Hastings chain is reversible with respect to the tempered BART
posterior. -/
theorem isReversibleMeasure_bartLazyTransitionMatrix (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    ProbabilityTheory.IsReversibleMeasure
      (bartLazyTransitionMatrix w prior X y σsq lam r T)
      (bartTemperedPosterior prior X y σsq lam T) := by
  rw [bartLazyTransitionMatrix_def]
  exact Matrix.isReversibleMeasure_lazyChain
    (isReversibleMeasure_bartTransitionMatrix w hprior X y hσ hlam r T)

/-- The tempered BART posterior is stationary for `bartLazyTransitionMatrix`. -/
theorem isStationaryMeasure_bartLazyTransitionMatrix (hm : 0 < m) (w : ProposalWeights)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (r : ℕ) (T : ℝ) :
    ProbabilityTheory.IsStationaryMeasure
      (bartLazyTransitionMatrix w prior X y σsq lam r T)
      (bartTemperedPosterior prior X y σsq lam T) := by
  rw [bartLazyTransitionMatrix_def, Matrix.isStationaryMeasure_lazyChain_iff]
  exact isStationaryMeasure_bartTransitionMatrix hm w hprior X y hσ hlam r T

end BartPosteriorAndTransitions

/-! ### Irreducibility of the BART Metropolis-Hastings chain -/

private theorem matrix_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    ∀ k i j, 0 ≤ (P ^ k) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (matrix_pow_nonneg hP k i m) (hP m j)

private theorem matrix_pow_add_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {k₁ k₂ : ℕ} {a b c : S}
    (h1 : 0 < (P ^ k₁) a b) (h2 : 0 < (P ^ k₂) b c) :
    0 < (P ^ (k₁ + k₂)) a c := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  refine Finset.single_le_sum (f := fun m ↦ (P ^ k₁) a m * (P ^ k₂) m c) ?_ (Finset.mem_univ b)
  intro m _
  exact mul_nonneg (matrix_pow_nonneg hP k₁ a m) (matrix_pow_nonneg hP k₂ m c)

private theorem bartTransitionMatrix_one_pos_of_grow_update {d B m n : ℕ}
    (hm : 0 < m) {w : ProposalWeights} (hgrow : 0 < w.growWeight) (hprune : 0 < w.pruneWeight)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ)
    (E : TreeStructureEnsemble d B m) (k : Fin m) (U : ProperTreeStructure d B)
    (hstep : IsGrowStep (E k).val U.val) :
    0 < bartTransitionMatrix w prior X y σsq lam 1 T E (Function.update E k U) ∧
      0 < bartTransitionMatrix w prior X y σsq lam 1 T (Function.update E k U) E := by
  set K := ensembleProposal m w
  set π := bartTemperedPosterior prior X y σsq lam T
  set E' := Function.update E k U
  have hne : E ≠ E' := by
    intro heq
    have hk : E k = U := by
      simpa [E'] using congr_fun heq k
    exact hstep.ne (congr_arg Subtype.val hk)
  have hK1 : 0 < K E E' :=
    ensembleProposal_update_pos hm E k U
      (singleTreeProposal_pos_of_grow hgrow (mem_growNeighbors_iff.mpr hstep))
  have hupd_back : Function.update E' k (E k) = E := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [E']
    · simp [E', Function.update_of_ne hj]
  have hK2 : 0 < K E' E := by
    rw [← hupd_back]
    refine ensembleProposal_update_pos hm E' k (E k) ?_
    have hEk : E' k = U := Function.update_self k U E
    rw [hEk]
    exact singleTreeProposal_pos_of_prune hprune (mem_pruneNeighbors_iff.mpr hstep)
  have hπE : 0 < π E := bartTemperedPosterior_pos hprior X y hσ hlam T E
  have hπE' : 0 < π E' := bartTemperedPosterior_pos hprior X y hσ hlam T E'
  constructor
  · rw [bartTransitionMatrix_def, pow_one, Matrix.metropolisHastings_apply_of_ne _ _ hne]
    exact lt_min hK1 (mul_pos (div_pos hπE' hπE) hK2)
  · rw [bartTransitionMatrix_def, pow_one, Matrix.metropolisHastings_apply_of_ne _ _ hne.symm]
    exact lt_min hK2 (mul_pos (div_pos hπE hπE') hK1)

private theorem exists_pow_pos_update_of_reflTransGen_grow {d B m n : ℕ}
    (hm : 0 < m) {w : ProposalWeights} (hgrow : 0 < w.growWeight) (hprune : 0 < w.pruneWeight)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ)
    (E : TreeStructureEnsemble d B m) (k : Fin m) {U V : ProperTreeStructure d B}
    (hreach : Relation.ReflTransGen
      (fun A C : ProperTreeStructure d B ↦ IsGrowStep A.val C.val) U V) :
    (∃ t : ℕ, 0 < (bartTransitionMatrix w prior X y σsq lam 1 T ^ t)
        (Function.update E k U) (Function.update E k V)) ∧
      (∃ t : ℕ, 0 < (bartTransitionMatrix w prior X y σsq lam 1 T ^ t)
        (Function.update E k V) (Function.update E k U)) := by
  have hPnonneg : ∀ A C, 0 ≤ bartTransitionMatrix w prior X y σsq lam 1 T A C :=
    (Matrix.mem_rowStochastic.mp
      (bartTransitionMatrix_mem_rowStochastic hm w hprior X y hσ hlam 1 T)).1
  induction hreach with
  | refl =>
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | @tail W Z _ hstep ih =>
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := ih
    have hstep' : IsGrowStep ((Function.update E k W) k).val Z.val := by
      simpa [Function.update_self] using hstep
    have hpair := bartTransitionMatrix_one_pos_of_grow_update hm hgrow hprune hprior X y
      hσ hlam T (Function.update E k W) k Z hstep'
    have hupd : Function.update (Function.update E k W) k Z = Function.update E k Z := by
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [hupd] at hpair
    refine ⟨⟨t₁ + 1, ?_⟩, ⟨1 + t₂, ?_⟩⟩
    · exact matrix_pow_add_pos hPnonneg ht₁ (by simpa [pow_one] using hpair.1)
    · exact matrix_pow_add_pos hPnonneg (by simpa [pow_one] using hpair.2) ht₂

private theorem exists_pow_pos_prefix_to_ensemble {d B m n : ℕ} [NeZero B]
    (hm : 0 < m) {w : ProposalWeights} (hgrow : 0 < w.growWeight) (hprune : 0 < w.pruneWeight)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ)
    (E : TreeStructureEnsemble d B m) :
    ∀ j : ℕ, j ≤ m →
      let F : TreeStructureEnsemble d B m :=
        fun i ↦ if i.val < j then E i else ProperTreeStructure.trivial
      (∃ t : ℕ, 0 < (bartTransitionMatrix w prior X y σsq lam 1 T ^ t)
          TreeStructureEnsemble.trivial F) ∧
        (∃ t : ℕ, 0 < (bartTransitionMatrix w prior X y σsq lam 1 T ^ t)
          F TreeStructureEnsemble.trivial)
  | 0, _ => by
    have hF : (fun _ : Fin m ↦ (ProperTreeStructure.trivial : ProperTreeStructure d B)) =
        TreeStructureEnsemble.trivial := TreeStructureEnsemble.trivial_def.symm
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [hF]
  | j + 1, hj => by
    have hPnonneg : ∀ A C, 0 ≤ bartTransitionMatrix w prior X y σsq lam 1 T A C :=
      (Matrix.mem_rowStochastic.mp
        (bartTransitionMatrix_mem_rowStochastic hm w hprior X y hσ hlam 1 T)).1
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ :=
      exists_pow_pos_prefix_to_ensemble hm hgrow hprune hprior X y hσ hlam T E j
        (Nat.le_of_succ_le hj)
    set k : Fin m := ⟨j, hj⟩
    set Fprev : TreeStructureEnsemble d B m :=
      fun i ↦ if i.val < j then E i else ProperTreeStructure.trivial
    set Fnext : TreeStructureEnsemble d B m :=
      fun i ↦ if i.val < j + 1 then E i else ProperTreeStructure.trivial
    have hprev_eq : Function.update Fprev k ProperTreeStructure.trivial = Fprev := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [Fprev, k]
      · exact Function.update_of_ne hi _ _
    have hnext_eq : Function.update Fprev k (E k) = Fnext := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [Fnext, k]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ j := fun h ↦ hi (Fin.ext h)
        have hiff : i.val ≤ j ↔ i.val < j := by omega
        simp [Fprev, Fnext, hiff]
    obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ :=
      exists_pow_pos_update_of_reflTransGen_grow hm hgrow hprune hprior X y hσ hlam T
        Fprev k (reflTransGen_isGrowStep_from_trivial (E k))
    rw [hprev_eq, hnext_eq] at hs₁ hs₂
    exact ⟨⟨t₁ + s₁, matrix_pow_add_pos hPnonneg ht₁ hs₁⟩,
      ⟨s₂ + t₂, matrix_pow_add_pos hPnonneg hs₂ ht₂⟩⟩

/-- The single-proposal-step (`r = 1`) BART Metropolis-Hastings transition matrix is
irreducible whenever `B ≠ 0`, `m > 0`, both grow and prune weights are strictly positive,
the prior is strictly positive, and `σsq, lam > 0`. -/
theorem isIrreducible_bartTransitionMatrix {d B m n : ℕ} [NeZero B]
    (hm : 0 < m) {w : ProposalWeights} (hgrow : 0 < w.growWeight) (hprune : 0 < w.pruneWeight)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ) :
    (bartTransitionMatrix w prior X y σsq lam 1 T).IsIrreducible := by
  set P := bartTransitionMatrix w prior X y σsq lam 1 T
  have hstoch := bartTransitionMatrix_mem_rowStochastic hm w hprior X y hσ hlam 1 T
  have hPnonneg : ∀ A C, 0 ≤ P A C := (Matrix.mem_rowStochastic.mp hstoch).1
  rw [Matrix.isIrreducible_iff_exists_pow_pos hPnonneg]
  have hreach_all : ∀ E₁ E₂ : TreeStructureEnsemble d B m, ∃ t : ℕ, 0 < (P ^ t) E₁ E₂ := by
    intro E₁ E₂
    have h1 := (exists_pow_pos_prefix_to_ensemble hm hgrow hprune hprior X y hσ hlam T
      E₁ m le_rfl).2
    have h2 := (exists_pow_pos_prefix_to_ensemble hm hgrow hprune hprior X y hσ hlam T
      E₂ m le_rfl).1
    have hEq1 :
        (fun i : Fin m ↦ if i.val < m then E₁ i else ProperTreeStructure.trivial) = E₁ := by
      funext i; simp [i.isLt]
    have hEq2 :
        (fun i : Fin m ↦ if i.val < m then E₂ i else ProperTreeStructure.trivial) = E₂ := by
      funext i; simp [i.isLt]
    rw [hEq1] at h1
    rw [hEq2] at h2
    obtain ⟨t₁, ht₁⟩ := h1
    obtain ⟨t₂, ht₂⟩ := h2
    exact ⟨t₁ + t₂, matrix_pow_add_pos hPnonneg ht₁ ht₂⟩
  intro E₁ E₂
  by_cases hne : E₁ = E₂
  · subst hne
    by_cases hother : ∃ E' : TreeStructureEnsemble d B m, E' ≠ E₁
    · obtain ⟨E', hE'⟩ := hother
      obtain ⟨t₁, ht₁⟩ := hreach_all E₁ E'
      obtain ⟨t₂, ht₂⟩ := hreach_all E' E₁
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have ht0 : t₁ = 0 := by omega
        subst ht0
        simp [hE'.symm] at ht₁
      exact ⟨t₁ + t₂, by omega, matrix_pow_add_pos hPnonneg ht₁ ht₂⟩
    · push Not at hother
      refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]
      have hsum : ∑ E' : TreeStructureEnsemble d B m, P E₁ E' = 1 := by
        simpa [Matrix.mulVec, dotProduct] using
          congr_fun (Matrix.mem_rowStochastic.mp hstoch).2 E₁
      have hsing : ∑ E' : TreeStructureEnsemble d B m, P E₁ E' = P E₁ E₁ :=
        Finset.sum_eq_single E₁ (fun E' _ hne' ↦ absurd (hother E') hne')
          (fun h ↦ absurd (Finset.mem_univ E₁) h)
      linarith
  · obtain ⟨t, ht⟩ := hreach_all E₁ E₂
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      simp [hne] at ht
    exact ⟨t, ht_pos, ht⟩

/-- The lazy single-proposal-step BART Metropolis-Hastings transition matrix is primitive
whenever `B ≠ 0`, `m > 0`, both grow and prune weights are positive, the prior is strictly
positive, and `σsq, lam > 0`. -/
theorem isPrimitive_bartLazyTransitionMatrix {d B m n : ℕ} [NeZero B]
    (hm : 0 < m) {w : ProposalWeights} (hgrow : 0 < w.growWeight) (hprune : 0 < w.pruneWeight)
    {prior : TreeStructureEnsemble d B m → ℝ} (hprior : ∀ E, 0 < prior E)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
    {σsq lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam) (T : ℝ) :
    (bartLazyTransitionMatrix w prior X y σsq lam 1 T).IsPrimitive := by
  rw [bartLazyTransitionMatrix_def]
  exact Matrix.isPrimitive_lazyChain_of_isIrreducible
    (isIrreducible_bartTransitionMatrix hm hgrow hprune hprior X y hσ hlam T)

/-! ### Bridge to Markov kernels and canonical Markov chain laws -/

/-- Convert a real row-stochastic matrix into a nonnegative real (`ℝ≥0`) row-stochastic matrix
via entrywise `Real.toNNReal`. -/
noncomputable def toRowStochasticNNReal {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ (P i j).toNNReal, by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun _ _ ↦ by positivity, ?_⟩
    ext i
    have hnonneg := (Matrix.mem_rowStochastic.mp hP).1
    have hrow := congr_fun (Matrix.mem_rowStochastic.mp hP).2 i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.of_apply,
      NNReal.coe_sum, NNReal.coe_one]
    have hcoe : (∑ j : S, ((P i j).toNNReal : ℝ)) = ∑ j : S, P i j :=
      Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal (P i j) (hnonneg i j)
    rw [hcoe]
    simpa [Matrix.mulVec, dotProduct] using hrow⟩

/-- Definitional unfolding lemma for the underlying matrix of `toRowStochasticNNReal`. -/
theorem toRowStochasticNNReal_val_def {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    (toRowStochasticNNReal hP).val = Matrix.of fun i j ↦ (P i j).toNNReal := by rfl

/-- Entrywise value of `toRowStochasticNNReal`. -/
@[simp] theorem toRowStochasticNNReal_val_apply {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    (toRowStochasticNNReal hP).val i j = (P i j).toNNReal := by rfl

section BartMarkovChainLaw

variable {d B m n : ℕ}
  [MeasurableSpace (TreeStructureEnsemble d B m)]
  [MeasurableSingletonClass (TreeStructureEnsemble d B m)]
  (w : ProposalWeights) (prior : TreeStructureEnsemble d B m → ℝ)
  (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n))
  (σsq lam : ℝ) (r : ℕ) (T : ℝ)
  (hm : 0 < m) (hprior : ∀ E, 0 < prior E) (hσ : 0 < σsq) (hlam : 0 < lam)

/-- The Markov kernel associated with the BART Metropolis-Hastings transition matrix. -/
noncomputable def bartMarkovKernel :
    ProbabilityTheory.Kernel (TreeStructureEnsemble d B m) (TreeStructureEnsemble d B m) :=
  Matrix.rowStochastic.toKernel
    (toRowStochasticNNReal (bartTransitionMatrix_mem_rowStochastic hm w hprior X y hσ hlam r T))

/-- Definitional unfolding lemma for `bartMarkovKernel`. -/
theorem bartMarkovKernel_def :
    bartMarkovKernel w prior X y σsq lam r T hm hprior hσ hlam =
      Matrix.rowStochastic.toKernel
        (toRowStochasticNNReal
          (bartTransitionMatrix_mem_rowStochastic hm w hprior X y hσ hlam r T)) := by rfl

/-- `bartMarkovKernel` is a Markov kernel. -/
instance instIsMarkovKernelBartMarkovKernel :
    ProbabilityTheory.IsMarkovKernel
      (bartMarkovKernel w prior X y σsq lam r T hm hprior hσ hlam) := by
  rw [bartMarkovKernel_def]
  infer_instance

/-- Transition mass of `bartMarkovKernel` on a singleton ensemble equals the corresponding
entry of `bartTransitionMatrix` lifted to `ℝ≥0∞`. -/
@[simp] theorem bartMarkovKernel_apply_singleton (E E' : TreeStructureEnsemble d B m) :
    bartMarkovKernel w prior X y σsq lam r T hm hprior hσ hlam E {E'} =
      ENNReal.ofReal (bartTransitionMatrix w prior X y σsq lam r T E E') := by
  rw [bartMarkovKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    toRowStochasticNNReal_val_apply]
  rfl

/-- Canonical Markov chain path law on `ℕ → TreeStructureEnsemble d B m` starting from the
trivial all-leaf ensemble `TreeStructureEnsemble.trivial` with transition kernel
`bartMarkovKernel`. -/
noncomputable def bartChainLaw [NeZero B] :
    MeasureTheory.Measure (ℕ → TreeStructureEnsemble d B m) :=
  TauCeti.Probability.markovChainLaw
    (MeasureTheory.Measure.dirac TreeStructureEnsemble.trivial)
    (bartMarkovKernel w prior X y σsq lam r T hm hprior hσ hlam)

/-- Definitional unfolding lemma for `bartChainLaw`. -/
theorem bartChainLaw_def [NeZero B] :
    bartChainLaw w prior X y σsq lam r T hm hprior hσ hlam =
      TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac TreeStructureEnsemble.trivial)
        (bartMarkovKernel w prior X y σsq lam r T hm hprior hσ hlam) := by rfl

/-- `bartChainLaw` is a probability measure on sample paths. -/
instance instIsProbabilityMeasureBartChainLaw [NeZero B] :
    MeasureTheory.IsProbabilityMeasure
      (bartChainLaw w prior X y σsq lam r T hm hprior hσ hlam) := by
  rw [bartChainLaw_def]
  infer_instance

/-- The initial marginal of `bartChainLaw` is the Dirac measure at
`TreeStructureEnsemble.trivial`. -/
theorem bartChainLaw_map_eval_zero [NeZero B] :
    (bartChainLaw w prior X y σsq lam r T hm hprior hσ hlam).map (fun ω ↦ ω 0) =
      MeasureTheory.Measure.dirac TreeStructureEnsemble.trivial := by
  rw [bartChainLaw_def]
  exact TauCeti.Probability.markovChainLaw_map_eval_zero
    (ν := MeasureTheory.Measure.dirac TreeStructureEnsemble.trivial)
    (κ := bartMarkovKernel w prior X y σsq lam r T hm hprior hσ hlam)

end BartMarkovChainLaw

/-! ### Concrete non-degenerate witness on `Fin 2 → Fin 2` -/

/-- `exampleTreeTwoTwo` is a proper grow neighbor of the trivial single-leaf tree on
`Fin 2 → Fin 2`. -/
theorem exampleTreeTwoTwo_mem_growNeighbors_trivial :
    exampleTreeTwoTwo ∈
      growNeighbors (ProperTreeStructure.trivial : ProperTreeStructure 2 2) := by
  rw [mem_growNeighbors_iff, ProperTreeStructure.trivial_val, exampleTreeTwoTwo_val]
  exact IsGrowStep.root 0 0

/-- The trivial single-leaf tree is a proper prune neighbor of `exampleTreeTwoTwo`. -/
theorem trivial_mem_pruneNeighbors_exampleTreeTwoTwo :
    (ProperTreeStructure.trivial : ProperTreeStructure 2 2) ∈
      pruneNeighbors exampleTreeTwoTwo :=
  mem_growNeighbors_iff_mem_pruneNeighbors.mp exampleTreeTwoTwo_mem_growNeighbors_trivial

/-- Under uniform proposal weights, the single-tree proposal assigns strictly positive
probability to growing the trivial tree into `exampleTreeTwoTwo`. -/
theorem singleTreeProposal_uniform_trivial_exampleTreeTwoTwo_pos :
    0 < singleTreeProposal ProposalWeights.uniform
      (ProperTreeStructure.trivial : ProperTreeStructure 2 2) exampleTreeTwoTwo :=
  singleTreeProposal_pos_of_grow (by simp [ProposalWeights.uniform_growWeight])
    exampleTreeTwoTwo_mem_growNeighbors_trivial

/-- Under uniform proposal weights with `m = 1`, the ensemble proposal assigns strictly
positive probability to moving from the trivial ensemble to the singleton ensemble containing
`exampleTreeTwoTwo`. -/
theorem ensembleProposal_uniform_trivial_exampleTreeTwoTwo_pos :
    0 < ensembleProposal 1 ProposalWeights.uniform
      (TreeStructureEnsemble.trivial : TreeStructureEnsemble 2 2 1)
      (fun _ ↦ exampleTreeTwoTwo) := by
  have hupd : Function.update (TreeStructureEnsemble.trivial : TreeStructureEnsemble 2 2 1)
      0 exampleTreeTwoTwo = fun _ ↦ exampleTreeTwoTwo := by
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp
  rw [← hupd]
  exact ensembleProposal_update_pos Nat.one_pos TreeStructureEnsemble.trivial 0 exampleTreeTwoTwo
    (by simpa [TreeStructureEnsemble.trivial_apply] using
      singleTreeProposal_uniform_trivial_exampleTreeTwoTwo_pos)

end RegressionTree
