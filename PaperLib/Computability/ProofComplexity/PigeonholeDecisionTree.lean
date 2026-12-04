module

public import PaperLib.Computability.FormalLanguage.DTreeQBFGameSearchInterop.DecisionTreeSearchCNFRefutationQBFGameBridge
public import PaperLib.Computability.ProofComplexity.CookReckhow
public import PaperLib.Computability.ProofComplexity.Pigeonhole

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# Cook--Reckhow Simulations, Decision-Tree Refutation Proof Systems, and Pigeonhole Lower Bounds

This module bridges Cook--Reckhow abstract and polynomial proof systems
(`ProofComplexity.IsAbstractProofMap`, `ProofComplexity.IsCookReckhowProofMap`,
`ProofComplexity.Simulates`, `ProofComplexity.PolySizeSimulates`,
`ProofComplexity.PolySizeEquiv`, `ProofComplexity.PSimulates`) with propositional pigeonhole
formulas (`ProofComplexity.phpVar`, `ProofComplexity.phpPigeonClause`,
`ProofComplexity.phpHoleClause`, `ProofComplexity.phpCNF`) and false-clause Boolean decision-tree
refutations (`IsDTreeCNFRefutation`).

## Main declarations

- `PaperLib.Computability.ProofComplexity.cookReckhow_simulates_preorder_reflTrans`:
  preorder laws (reflexivity and transitivity) for `ProofComplexity.Simulates`, together with
  soundness, completeness, and polynomial size-bound transport along simulations.
- `PaperLib.Computability.ProofComplexity.DTreeRefutationProof`,
  `PaperLib.Computability.ProofComplexity.ReadOnceDTreeRefutationProof`,
  `PaperLib.Computability.ProofComplexity.isAbstractProofMap_dtreeRefutationProofMap`,
  `PaperLib.Computability.ProofComplexity.polySizeEquiv_dtree_readOnce_leaves`:
  instantiates false-clause and read-once decision-tree refutations as abstract proof maps for
  `ProofComplexity.UNSAT` and proves exact linear-polynomial equivalence under leaves, edges, and
  depth via `pruneDTree`.
- `PaperLib.Computability.ProofComplexity.isAbstractProofMap_readOnceForallTreeProofMap`:
  instantiates read-once Herbrand decision-tree strategies as an abstract proof map for
  `ProofComplexity.FQBF`.
- `PaperLib.Computability.ProofComplexity.phpCNF_pigeonHoleCounting_unsatisfiable`:
  counting unsatisfiability of `ProofComplexity.phpCNF m n` for all `n < m` and the exact
  satisfiability dichotomy `(phpCNF m n).IsUnsatisfiable ↔ n < m`.
- `PaperLib.Computability.ProofComplexity.phpPigeonClause_dtreeRefutation_leafLowerBound`:
  exponential Prover--Delayer lower bound `2 ^ n ≤ T.numLeaves` (plus `2 ^ n + 1 ≤ T.numLeaves`
  for `1 ≤ n`, `n ≤ T.depth`, and pigeon-clause leaf coverage) for every false-clause
  decision-tree refutation of `ProofComplexity.phpCNF (n + 1) n`.
- `PaperLib.Computability.ProofComplexity.phpTwoToOneProof`,
  `PaperLib.Computability.ProofComplexity.phpTwoToOne_dtreeRefutation_optimal`:
  exact, provably optimal 3-leaf, 4-edge, depth-2 read-once decision-tree refutation of
  `ProofComplexity.phpCNF 2 1`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Computability.ProofComplexity

open _root_.Computability.DTreeQBFCookReckhowInterop QueryComplexity PaperLib.ProofComplexity
  _root_.ProofComplexity BooleanFunction

/-! ### 1. Cook--Reckhow Simulation Preorder and Transport Laws -/

section CookReckhowTransport

/-- Preorder laws for `ProofComplexity.Simulates`: reflexivity and transitivity across arbitrary
proof-object carrier types. -/
theorem cookReckhow_simulates_preorder_reflTrans {α β₁ β₂ β₃ : Type*} :
    (∀ f : β₁ → α, Simulates f f) ∧
      (∀ (f₁ : β₁ → α) (f₂ : β₂ → α) (f₃ : β₃ → α),
        Simulates f₁ f₂ → Simulates f₂ f₃ → Simulates f₁ f₃) :=
  ⟨fun f ↦ Simulates.refl f, fun _ _ _ h₁₂ h₂₃ ↦ Simulates.trans h₁₂ h₂₃⟩

/-- If `f₂` simulates `f₁`, then the range of `f₁` is contained in the range of `f₂`. -/
theorem simulates_range_subset {α β₁ β₂ : Type*} {f₁ : β₁ → α} {f₂ : β₂ → α}
    (hsim : Simulates f₁ f₂) :
    Set.range f₁ ⊆ Set.range f₂ := by
  rcases (simulates_iff.mp hsim) with ⟨h, hh⟩
  rintro _ ⟨π, rfl⟩
  exact ⟨h π, hh π⟩

/-- Soundness transports backwards along `Simulates`: if `f₂` is sound for `L` and simulates `f₁`,
then `f₁` is also sound for `L`. -/
theorem simulates_soundness_transport {α β₁ β₂ : Type*} {L : Set α} {f₁ : β₁ → α} {f₂ : β₂ → α}
    (hsim : Simulates f₁ f₂) (hsound₂ : ∀ π₂, f₂ π₂ ∈ L) :
    ∀ π₁, f₁ π₁ ∈ L := by
  rcases (simulates_iff.mp hsim) with ⟨h, hh⟩
  intro π₁
  rw [← hh π₁]
  exact hsound₂ (h π₁)

/-- Completeness transports forwards along `Simulates`: if `f₁` is complete for `L` and `f₂`
simulates `f₁`, then `f₂` is also complete for `L`. -/
theorem simulates_completeness_transport {α β₁ β₂ : Type*} {L : Set α} {f₁ : β₁ → α} {f₂ : β₂ → α}
    (hsim : Simulates f₁ f₂) (hcomp₁ : ∀ x ∈ L, ∃ π₁, f₁ π₁ = x) :
    ∀ x ∈ L, ∃ π₂, f₂ π₂ = x := by
  rcases (simulates_iff.mp hsim) with ⟨h, hh⟩
  intro x hx
  obtain ⟨π₁, rfl⟩ := hcomp₁ x hx
  exact ⟨h π₁, hh π₁⟩

/-- Sandwich criterion: if `f₂` is sound for `L` and simulates a proof map `f₁` complete for `L`,
then `f₂` is an abstract proof map for `L`. -/
theorem isAbstractProofMap_of_simulates_complete_sound {α β₁ β₂ : Type*} {L : Set α}
    {f₁ : β₁ → α} {f₂ : β₂ → α} (hsim : Simulates f₁ f₂)
    (hcomp₁ : ∀ x ∈ L, ∃ π₁, f₁ π₁ = x) (hsound₂ : ∀ π₂, f₂ π₂ ∈ L) :
    IsAbstractProofMap L f₂ :=
  ⟨hsound₂, simulates_completeness_transport hsim hcomp₁⟩

/-- Mutually simulating proof maps validate the same target language `L`. -/
theorem isAbstractProofMap_iff_of_mutual_simulates {α β₁ β₂ : Type*} {L : Set α}
    {f₁ : β₁ → α} {f₂ : β₂ → α} (h₁₂ : Simulates f₁ f₂) (h₂₁ : Simulates f₂ f₁) :
    IsAbstractProofMap L f₁ ↔ IsAbstractProofMap L f₂ := by
  rw [isAbstractProofMap_iff_range, isAbstractProofMap_iff_range]
  have hEq : Set.range f₁ = Set.range f₂ :=
    Set.Subset.antisymm (simulates_range_subset h₁₂) (simulates_range_subset h₂₁)
  rw [hEq]

/-- Polynomial-size simulation transports proof-size upper bounds up to a fixed polynomial `p`. -/
theorem polySizeSimulates_sizeBound_transport {α β₁ β₂ : Type*}
    {sz₁ : β₁ → ℕ} {sz₂ : β₂ → ℕ} {f₁ : β₁ → α} {f₂ : β₂ → α}
    (hsim : PolySizeSimulates sz₁ sz₂ f₁ f₂) :
    ∃ p : Polynomial ℕ, ∀ (x : α) (s : ℕ),
      (∃ π₁ : β₁, f₁ π₁ = x ∧ sz₁ π₁ ≤ s) →
        ∃ π₂ : β₂, f₂ π₂ = x ∧ sz₂ π₂ ≤ p.eval s := by
  rcases (polySizeSimulates_iff.mp hsim) with ⟨h, p, hf, hsz⟩
  refine ⟨p, fun x s ⟨π₁, hx, hs⟩ ↦ ?_⟩
  exact ⟨h π₁, (hf π₁).trans hx, (hsz π₁).trans (p.monotone_eval_nat hs)⟩

/-- `PSimulates` transports both soundness and polynomial proof-length upper bounds. -/
theorem pSimulates_soundness_and_length_transport {α : Type} {L : Set α}
    {f₁ f₂ : List Bool → α} (hsim : PSimulates f₁ f₂) :
    ((∀ π₂, f₂ π₂ ∈ L) → ∀ π₁, f₁ π₁ ∈ L) ∧
      ∃ p : Polynomial ℕ, ∀ (x : α) (s : ℕ),
        (∃ π₁ : List Bool, f₁ π₁ = x ∧ π₁.length ≤ s) →
          ∃ π₂ : List Bool, f₂ π₂ = x ∧ π₂.length ≤ p.eval s :=
  ⟨simulates_soundness_transport hsim.toSimulates,
    polySizeSimulates_sizeBound_transport hsim.toPolySizeSimulates⟩

/-- Pre-composing a Cook--Reckhow proof map `f` with a polynomial-time computable re-encoding `g`
that is simulated by `f` (and simulates `f`) preserves `IsCookReckhowProofMap`. -/
theorem isCookReckhowProofMap_comp_of_simulates {α : Type} {ea : α → List Bool} {L : Set α}
    {f : List Bool → α} {g : List Bool → List Bool}
    (hf : IsCookReckhowProofMap ea L f)
    (hg : Computability.ComputableInPolyTime (id : List Bool → List Bool) id g)
    (hsim : Simulates f (f ∘ g)) :
    IsCookReckhowProofMap ea L (f ∘ g) := by
  rw [isCookReckhowProofMap_def] at hf ⊢
  refine ⟨Computability.ComputableInPolyTime.comp hg hf.1, ?_⟩
  have hcomp_sim : Simulates (f ∘ g) f := simulates_iff.mpr ⟨g, fun _ ↦ rfl⟩
  exact (isAbstractProofMap_iff_of_mutual_simulates hsim hcomp_sim).mp hf.2

end CookReckhowTransport

/-! ### 2. Decision-Tree Refutation Proof Maps for `UNSAT` and `FQBF` -/

section DTreeProofSystem

/-- Certified false-clause decision-tree refutation proof object for propositional `UNSAT`. -/
structure DTreeRefutationProof where
  /-- Number of propositional variables. -/
  numVars : ℕ
  /-- Target propositional CNF formula. -/
  formula : CNF numVars
  /-- Boolean decision tree outputting a falsified clause on every assignment. -/
  tree : DTree (Fin numVars) Bool (Clause numVars)
  /-- Soundness witness that `tree` refutes `formula`. -/
  isRefutation : IsDTreeCNFRefutation formula tree

/-- Certified read-once false-clause decision-tree refutation proof object for `UNSAT`. -/
structure ReadOnceDTreeRefutationProof extends DTreeRefutationProof where
  /-- Read-once witness ensuring no variable is queried twice along any root-to-leaf path. -/
  readOnce : tree.IsReadOnce

/-- Abstract proof map assigning each `DTreeRefutationProof` to its target `(n, φ)` pair. -/
def dtreeRefutationProofMap (π : DTreeRefutationProof) : (n : ℕ) × CNF n :=
  ⟨π.numVars, π.formula⟩

/-- Definitional unfolding of `dtreeRefutationProofMap`. -/
theorem dtreeRefutationProofMap_def :
    dtreeRefutationProofMap = fun π ↦ ⟨π.numVars, π.formula⟩ := by rfl

/-- Pointwise evaluation of `dtreeRefutationProofMap`. -/
@[simp, grind =] theorem dtreeRefutationProofMap_apply (π : DTreeRefutationProof) :
    dtreeRefutationProofMap π = ⟨π.numVars, π.formula⟩ := by rfl

/-- Abstract proof map assigning each `ReadOnceDTreeRefutationProof` to its target `(n, φ)`. -/
def readOnceDTreeRefutationProofMap (π : ReadOnceDTreeRefutationProof) : (n : ℕ) × CNF n :=
  ⟨π.numVars, π.formula⟩

/-- Definitional unfolding of `readOnceDTreeRefutationProofMap`. -/
theorem readOnceDTreeRefutationProofMap_def :
    readOnceDTreeRefutationProofMap = fun π ↦ ⟨π.numVars, π.formula⟩ := by rfl

/-- Pointwise evaluation of `readOnceDTreeRefutationProofMap`. -/
@[simp, grind =] theorem readOnceDTreeRefutationProofMap_apply
    (π : ReadOnceDTreeRefutationProof) :
    readOnceDTreeRefutationProofMap π = ⟨π.numVars, π.formula⟩ := by rfl

/-- Leaf-count size measure on `DTreeRefutationProof`. -/
def dtreeProofLeaves (π : DTreeRefutationProof) : ℕ := π.tree.numLeaves

/-- Definitional unfolding of `dtreeProofLeaves`. -/
theorem dtreeProofLeaves_def : dtreeProofLeaves = fun π ↦ π.tree.numLeaves := by rfl

/-- Pointwise evaluation of `dtreeProofLeaves`. -/
@[simp, grind =] theorem dtreeProofLeaves_apply (π : DTreeRefutationProof) :
    dtreeProofLeaves π = π.tree.numLeaves := by rfl

/-- Edge-count size measure on `DTreeRefutationProof`. -/
def dtreeProofEdges (π : DTreeRefutationProof) : ℕ := π.tree.numEdges

/-- Definitional unfolding of `dtreeProofEdges`. -/
theorem dtreeProofEdges_def : dtreeProofEdges = fun π ↦ π.tree.numEdges := by rfl

/-- Pointwise evaluation of `dtreeProofEdges`. -/
@[simp, grind =] theorem dtreeProofEdges_apply (π : DTreeRefutationProof) :
    dtreeProofEdges π = π.tree.numEdges := by rfl

/-- Query-depth size measure on `DTreeRefutationProof`. -/
def dtreeProofDepth (π : DTreeRefutationProof) : ℕ := π.tree.depth

/-- Definitional unfolding of `dtreeProofDepth`. -/
theorem dtreeProofDepth_def : dtreeProofDepth = fun π ↦ π.tree.depth := by rfl

/-- Pointwise evaluation of `dtreeProofDepth`. -/
@[simp, grind =] theorem dtreeProofDepth_apply (π : DTreeRefutationProof) :
    dtreeProofDepth π = π.tree.depth := by rfl

/-- Prunes a general `DTreeRefutationProof` into a `ReadOnceDTreeRefutationProof` of the same
formula without increasing leaf count, edge count, or depth. -/
def DTreeRefutationProof.prune (π : DTreeRefutationProof) : ReadOnceDTreeRefutationProof where
  numVars := π.numVars
  formula := π.formula
  tree := pruneDTree (fun _ ↦ none) π.tree
  isRefutation := isDTreeCNFRefutation_pruneDTree_empty π.isRefutation
  readOnce := isReadOnce_pruneDTree_empty π.tree

/-- `DTreeRefutationProof.prune` preserves `numVars`. -/
@[simp, grind =] theorem DTreeRefutationProof.prune_numVars (π : DTreeRefutationProof) :
    π.prune.numVars = π.numVars := by rfl

/-- `DTreeRefutationProof.prune` preserves the target formula in `(n : ℕ) × CNF n`. -/
theorem readOnceDTreeRefutationProofMap_prune (π : DTreeRefutationProof) :
    readOnceDTreeRefutationProofMap π.prune = dtreeRefutationProofMap π := by rfl

/-- False-clause decision-tree refutations form an `IsAbstractProofMap` for `UNSAT`. -/
theorem isAbstractProofMap_dtreeRefutationProofMap :
    IsAbstractProofMap UNSAT dtreeRefutationProofMap := by
  rw [isAbstractProofMap_def]
  refine ⟨fun π ↦ ?_, fun ⟨n, φ⟩ hφ ↦ ?_⟩
  · rw [mem_unsat_iff, dtreeRefutationProofMap_apply]
    exact dtree_leafFalsifiedClause_certifies_unsatCNF π.isRefutation
  · rw [mem_unsat_iff] at hφ
    obtain ⟨T, hT, _, _, _⟩ := exists_readOnce_dtreeRefutation_of_unsat hφ
    exact ⟨⟨n, φ, T, hT⟩, rfl⟩

/-- Read-once false-clause decision-tree refutations form an `IsAbstractProofMap` for `UNSAT`. -/
theorem isAbstractProofMap_readOnceDTreeRefutationProofMap :
    IsAbstractProofMap UNSAT readOnceDTreeRefutationProofMap := by
  rw [isAbstractProofMap_def]
  refine ⟨fun π ↦ ?_, fun ⟨n, φ⟩ hφ ↦ ?_⟩
  · rw [mem_unsat_iff, readOnceDTreeRefutationProofMap_apply]
    exact dtree_leafFalsifiedClause_certifies_unsatCNF π.isRefutation
  · rw [mem_unsat_iff] at hφ
    obtain ⟨T, hT, hro, _, _⟩ := exists_readOnce_dtreeRefutation_of_unsat hφ
    exact ⟨⟨⟨n, φ, T, hT⟩, hro⟩, rfl⟩

/-- General and read-once decision-tree refutations are polynomially size-equivalent (with
identity polynomial `X`) under leaf count. -/
theorem polySizeEquiv_dtree_readOnce_leaves :
    PolySizeEquiv dtreeProofLeaves
      (fun π : ReadOnceDTreeRefutationProof ↦ π.tree.numLeaves)
      dtreeRefutationProofMap readOnceDTreeRefutationProofMap := by
  rw [polySizeEquiv_iff, polySizeSimulates_iff, polySizeSimulates_iff]
  refine ⟨⟨DTreeRefutationProof.prune, Polynomial.X, fun _ ↦ rfl, fun π ↦ ?_⟩,
    ⟨ReadOnceDTreeRefutationProof.toDTreeRefutationProof, Polynomial.X, fun _ ↦ rfl, fun π ↦ ?_⟩⟩
  · simpa [DTreeRefutationProof.prune, dtreeProofLeaves] using
      numLeaves_pruneDTree_le (fun _ ↦ none) π.tree
  · simp [dtreeProofLeaves]

/-- General and read-once decision-tree refutations are polynomially size-equivalent (with
identity polynomial `X`) under edge count. -/
theorem polySizeEquiv_dtree_readOnce_edges :
    PolySizeEquiv dtreeProofEdges
      (fun π : ReadOnceDTreeRefutationProof ↦ π.tree.numEdges)
      dtreeRefutationProofMap readOnceDTreeRefutationProofMap := by
  rw [polySizeEquiv_iff, polySizeSimulates_iff, polySizeSimulates_iff]
  refine ⟨⟨DTreeRefutationProof.prune, Polynomial.X, fun _ ↦ rfl, fun π ↦ ?_⟩,
    ⟨ReadOnceDTreeRefutationProof.toDTreeRefutationProof, Polynomial.X, fun _ ↦ rfl, fun π ↦ ?_⟩⟩
  · simpa [DTreeRefutationProof.prune, dtreeProofEdges] using
      numEdges_pruneDTree_le (fun _ ↦ none) π.tree
  · simp [dtreeProofEdges]

/-- General and read-once decision-tree refutations are polynomially size-equivalent (with
identity polynomial `X`) under query depth. -/
theorem polySizeEquiv_dtree_readOnce_depth :
    PolySizeEquiv dtreeProofDepth
      (fun π : ReadOnceDTreeRefutationProof ↦ π.tree.depth)
      dtreeRefutationProofMap readOnceDTreeRefutationProofMap := by
  rw [polySizeEquiv_iff, polySizeSimulates_iff, polySizeSimulates_iff]
  refine ⟨⟨DTreeRefutationProof.prune, Polynomial.X, fun _ ↦ rfl, fun π ↦ ?_⟩,
    ⟨ReadOnceDTreeRefutationProof.toDTreeRefutationProof, Polynomial.X, fun _ ↦ rfl, fun π ↦ ?_⟩⟩
  · simpa [DTreeRefutationProof.prune, dtreeProofDepth] using
      depth_pruneDTree_le (fun _ ↦ none) π.tree
  · simp [dtreeProofDepth]

/-- Certified read-once Herbrand decision-tree strategy proof object for `ProofComplexity.FQBF`. -/
structure ReadOnceForallTreeProof where
  /-- Target prenex `QCNF` formula. -/
  formula : QCNF
  /-- Family of read-once block-respecting Boolean decision trees for each variable. -/
  trees : Fin formula.numVars → DTree (Fin formula.numVars) Bool Bool
  /-- Witness that `trees` forms a winning universal strategy falsifying `formula`. -/
  isWinning : IsReadOnceForallTreeStrategy formula trees

/-- Abstract proof map assigning each `ReadOnceForallTreeProof` to its target `QCNF`. -/
def readOnceForallTreeProofMap (π : ReadOnceForallTreeProof) : QCNF := π.formula

/-- Definitional unfolding of `readOnceForallTreeProofMap`. -/
theorem readOnceForallTreeProofMap_def :
    readOnceForallTreeProofMap = fun π ↦ π.formula := by rfl

/-- Pointwise evaluation of `readOnceForallTreeProofMap`. -/
@[simp, grind =] theorem readOnceForallTreeProofMap_apply (π : ReadOnceForallTreeProof) :
    readOnceForallTreeProofMap π = π.formula := by rfl

/-- Read-once Herbrand decision-tree strategies form an `IsAbstractProofMap` for `FQBF`. -/
theorem isAbstractProofMap_readOnceForallTreeProofMap :
    IsAbstractProofMap FQBF readOnceForallTreeProofMap := by
  rw [isAbstractProofMap_def]
  refine ⟨fun π ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rw [mem_fqbf_iff, readOnceForallTreeProofMap_apply,
      qcnf_isFalse_iff_exists_readOnceForallTreeStrategy]
    exact ⟨π.trees, π.isWinning⟩
  · rw [mem_fqbf_iff, qcnf_isFalse_iff_exists_readOnceForallTreeStrategy] at hΦ
    rcases hΦ with ⟨trees, hwin⟩
    exact ⟨⟨Φ, trees, hwin⟩, rfl⟩

/-- The `FQBF` read-once Herbrand tree proof system simulates the `QCNF.ofPropCNF` embedding of
propositional `DTreeRefutationProof`s. -/
theorem simulates_dtreeRefutation_ofPropCNF_to_forallTree :
    Simulates (fun π : DTreeRefutationProof ↦ QCNF.ofPropCNF π.numVars π.formula)
      readOnceForallTreeProofMap := by
  rw [simulates_iff]
  have hpick : ∀ π : DTreeRefutationProof,
      ∃ ρ : ReadOnceForallTreeProof,
        readOnceForallTreeProofMap ρ = QCNF.ofPropCNF π.numVars π.formula := by
    intro π
    have hunsat : π.formula.IsUnsatisfiable :=
      dtree_leafFalsifiedClause_certifies_unsatCNF π.isRefutation
    have hfalse : (QCNF.ofPropCNF π.numVars π.formula).IsFalse := by
      rw [QCNF.isFalse_iff, qcnf_allExists_notIsTrue_iff_unsatCNF]
      exact hunsat
    exact isAbstractProofMap_readOnceForallTreeProofMap.2 _ (mem_fqbf_iff.mpr hfalse)
  exact ⟨fun π ↦ Classical.choose (hpick π), fun π ↦ Classical.choose_spec (hpick π)⟩

end DTreeProofSystem

/-! ### 3. Pigeonhole Counting Unsatisfiability and Exponential Decision-Tree Lower Bounds -/

section PigeonholeLowerBounds

/-- Counting unsatisfiability of `ProofComplexity.phpCNF m n` whenever `n < m`, directly via
`phpVar`, `phpPigeonClause`, `phpHoleClause`, and finite pigeonhole counting. -/
theorem phpCNF_pigeonHoleCounting_unsatisfiable {m n : ℕ} (hnm : n < m) :
    (phpCNF m n).IsUnsatisfiable := by
  rw [CNF.isUnsatisfiable_iff, CNF.isSatisfiable_iff]
  rintro ⟨σ, hsat⟩
  have hhole : ∀ i : Fin m, ∃ j : Fin n, σ (phpVar m n i j) = true := by
    intro i
    have hmem : phpPigeonClause m n i ∈ phpCNF m n :=
      mem_phpCNF_iff.mpr (Or.inl ⟨i, rfl⟩)
    have heval := (CNF.satisfies_iff.mp hsat) _ hmem
    rw [evalClause_eq_true_iff] at heval
    rcases heval with ⟨l, hl, hlt⟩
    rw [mem_phpPigeonClause_iff] at hl
    rcases hl with ⟨j, rfl⟩
    exact ⟨j, by simpa [Literal.eval_mk_true] using hlt⟩
  choose f hf using hhole
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin m) := by
    simpa using hnm
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmem : phpHoleClause m n i₁ i₂ (f i₁) ∈ phpCNF m n :=
    mem_phpCNF_iff.mpr (Or.inr ⟨i₁, i₂, f i₁, hne, rfl⟩)
  have heval := (CNF.satisfies_iff.mp hsat) _ hmem
  rw [evalClause_eq_true_iff] at heval
  rcases heval with ⟨l, hl, hlt⟩
  rw [mem_phpHoleClause_iff] at hl
  rcases hl with rfl | rfl
  · simp [Literal.eval_mk_false, hf i₁] at hlt
  · simp [Literal.eval_mk_false, heq, hf i₂] at hlt

/-- Exact unsatisfiability dichotomy for propositional pigeonhole formulas. -/
theorem phpCNF_isUnsatisfiable_iff_lt (m n : ℕ) :
    (phpCNF m n).IsUnsatisfiable ↔ n < m := by
  constructor
  · intro hunsat
    by_contra hle
    have hmn : m ≤ n := Nat.le_of_not_lt hle
    exact (CNF.isUnsatisfiable_iff.mp hunsat) (phpCNF_isSatisfiable_of_le hmn)
  · exact phpCNF_pigeonHoleCounting_unsatisfiable

/-- Exact satisfiability dichotomy for propositional pigeonhole formulas. -/
theorem phpCNF_isSatisfiable_iff_le (m n : ℕ) :
    (phpCNF m n).IsSatisfiable ↔ m ≤ n := by
  have h := phpCNF_isUnsatisfiable_iff_lt m n
  rw [CNF.isUnsatisfiable_iff] at h
  constructor
  · intro hsat
    by_contra hgt
    exact h.mpr (Nat.lt_of_not_ge hgt) hsat
  · exact phpCNF_isSatisfiable_of_le

/-- When `0 < n`, distinct pigeons have distinct pigeon clauses `phpPigeonClause m n i`. -/
theorem phpPigeonClause_injective {m n : ℕ} (hn : 0 < n) :
    Function.Injective (phpPigeonClause m n) := by
  intro i₁ i₂ hEq
  let j0 : Fin n := ⟨0, hn⟩
  have hmem : Literal.mk (phpVar m n i₁ j0) true ∈ phpPigeonClause m n i₂ := by
    rw [← hEq]
    exact mem_phpPigeonClause_iff.mpr ⟨j0, rfl⟩
  rw [mem_phpPigeonClause_iff] at hmem
  rcases hmem with ⟨j, hj⟩
  have hvar : phpVar m n i₁ j0 = phpVar m n i₂ j := congrArg Literal.var hj
  exact (phpVar_eq_iff.mp hvar).1

/-- Every pigeon clause (when `0 < n`) is distinct from every hole clause because their literals
have opposite polarities. -/
theorem phpPigeonClause_ne_phpHoleClause {m n : ℕ} (hn : 0 < n) (i i₁ i₂ : Fin m) (j : Fin n) :
    phpPigeonClause m n i ≠ phpHoleClause m n i₁ i₂ j := by
  intro hEq
  let j0 : Fin n := ⟨0, hn⟩
  have hmem : Literal.mk (phpVar m n i j0) true ∈ phpHoleClause m n i₁ i₂ j := by
    rw [← hEq]
    exact mem_phpPigeonClause_iff.mpr ⟨j0, rfl⟩
  rw [mem_phpHoleClause_iff] at hmem
  rcases hmem with h | h <;> exact Bool.noConfusion (congrArg Literal.polarity h)

/-- Critical assignment for pigeon `i` in `PHP_n^{n+1}`: matches the `n` pigeons `i' ≠ i`
bijectively to the `n` holes `Fin n` while leaving pigeon `i` unassigned. -/
def phpCriticalAssign (n : ℕ) (i : Fin (n + 1)) : Fin ((n + 1) * n) → Bool :=
  fun v ↦
    let p := finProdFinEquiv.symm v
    if p.1.1 < i.1 then decide (p.1.1 = p.2.1)
    else if i.1 < p.1.1 then decide (p.1.1 - 1 = p.2.1)
    else false

/-- Definitional evaluation of `phpCriticalAssign` at `phpVar (n + 1) n i' j`. -/
@[simp, grind =] theorem phpCriticalAssign_phpVar (n : ℕ) (i i' : Fin (n + 1)) (j : Fin n) :
    phpCriticalAssign n i (phpVar (n + 1) n i' j) =
      if i'.1 < i.1 then decide (i'.1 = j.1)
      else if i.1 < i'.1 then decide (i'.1 - 1 = j.1)
      else false := by
  simp [phpCriticalAssign, phpVar_def]

/-- `phpCriticalAssign n i` falsifies pigeon `i`'s pigeon clause. -/
theorem evalClause_phpPigeonClause_criticalAssign_self (n : ℕ) (i : Fin (n + 1)) :
    evalClause (phpPigeonClause (n + 1) n i) (phpCriticalAssign n i) = false := by
  rw [evalClause_eq_false_iff]
  intro l hl
  rw [mem_phpPigeonClause_iff] at hl
  rcases hl with ⟨j, rfl⟩
  simp [Literal.eval_mk_true]

/-- `phpCriticalAssign n i` satisfies every other pigeon's pigeon clause. -/
theorem evalClause_phpPigeonClause_criticalAssign_ne (n : ℕ) {i i' : Fin (n + 1)} (hne : i' ≠ i) :
    evalClause (phpPigeonClause (n + 1) n i') (phpCriticalAssign n i) = true := by
  rw [evalClause_eq_true_iff]
  by_cases hlt : i'.1 < i.1
  · let j : Fin n := ⟨i'.1, by omega⟩
    refine ⟨Literal.mk (phpVar (n + 1) n i' j) true, mem_phpPigeonClause_iff.mpr ⟨j, rfl⟩, ?_⟩
    simp [Literal.eval_mk_true, hlt, j]
  · have hgt : i.1 < i'.1 := by
      have hne' : i'.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      omega
    let j : Fin n := ⟨i'.1 - 1, by omega⟩
    refine ⟨Literal.mk (phpVar (n + 1) n i' j) true, mem_phpPigeonClause_iff.mpr ⟨j, rfl⟩, ?_⟩
    simp [Literal.eval_mk_true, hlt, hgt, j]

/-- `phpCriticalAssign n i` satisfies every hole clause `phpHoleClause (n + 1) n i₁ i₂ j` with
`i₁ ≠ i₂`. -/
theorem evalClause_phpHoleClause_criticalAssign (n : ℕ) (i : Fin (n + 1))
    {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂) (j : Fin n) :
    evalClause (phpHoleClause (n + 1) n i₁ i₂ j) (phpCriticalAssign n i) = true := by
  rw [evalClause_eq_true_iff]
  by_cases h1 : phpCriticalAssign n i (phpVar (n + 1) n i₁ j) = false
  · exact ⟨Literal.mk (phpVar (n + 1) n i₁ j) false,
      mem_phpHoleClause_iff.mpr (Or.inl rfl), by simp [Literal.eval_mk_false, h1]⟩
  · have h1t : phpCriticalAssign n i (phpVar (n + 1) n i₁ j) = true :=
      Bool.eq_true_of_not_eq_false h1
    have h2f : phpCriticalAssign n i (phpVar (n + 1) n i₂ j) = false := by
      rw [phpCriticalAssign_phpVar] at h1t ⊢
      have hne' : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      split_ifs at h1t ⊢ with h1lt h1gt h2lt h2gt <;> simp_all <;> omega
    exact ⟨Literal.mk (phpVar (n + 1) n i₂ j) false,
      mem_phpHoleClause_iff.mpr (Or.inr rfl), by simp [Literal.eval_mk_false, h2f]⟩

/-- Every decision-tree refutation of `phpCNF (n + 1) n` must output `phpPigeonClause (n + 1) n i`
on the critical assignment `phpCriticalAssign n i`. -/
theorem eval_criticalAssign_eq_phpPigeonClause (n : ℕ)
    {T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n))}
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) (i : Fin (n + 1)) :
    T.eval (phpCriticalAssign n i) = phpPigeonClause (n + 1) n i := by
  obtain ⟨hmem, hfalse⟩ := (isDTreeCNFRefutation_iff.mp hT) (phpCriticalAssign n i)
  rw [mem_phpCNF_iff] at hmem
  rcases hmem with ⟨i', hi'⟩ | ⟨i₁, i₂, j, hne, hhole⟩
  · by_cases heq : i' = i
    · rw [hi', heq]
    · rw [hi', evalClause_phpPigeonClause_criticalAssign_ne n heq] at hfalse
      cases hfalse
  · rw [hhole, evalClause_phpHoleClause_criticalAssign n i hne j] at hfalse
    cases hfalse

/-- Every pigeon clause `phpPigeonClause (n + 1) n i` appears in the leaf multiset of every
decision-tree refutation of `phpCNF (n + 1) n`. -/
theorem phpPigeonClause_mem_leafMultiset_of_refutation (n : ℕ)
    {T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n))}
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) (i : Fin (n + 1)) :
    phpPigeonClause (n + 1) n i ∈ T.leafMultiset := by
  rw [← eval_criticalAssign_eq_phpPigeonClause n hT i]
  exact eval_mem_leafMultiset T (phpCriticalAssign n i)

/-- Sensitivity lower bound on decision-tree query cost: if flipping any single coordinate in
`S : Finset I` changes `T.eval σ`, then `S.card ≤ T.cost σ`. -/
theorem card_sensitive_le_cost {I O : Type*} [DecidableEq I]
    (T : DTree I Bool O) (σ : I → Bool) (S : Finset I)
    (hsens : ∀ v ∈ S, T.eval (Function.update σ v (!σ v)) ≠ T.eval σ) :
    S.card ≤ T.cost σ := by
  induction T generalizing S with
  | leaf o =>
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact hsens v hv (by simp)
    simp [hS]
  | node u k ih =>
    rw [DTree.cost_node]
    have hsub : (S.erase u).card ≤ (k (σ u)).cost σ := by
      apply ih (σ u) (S.erase u)
      intro v hv
      have hne : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
      have h := hsens v hvS
      simpa [DTree.eval_node, Function.update_of_ne hne.symm] using h
    have hcard : S.card ≤ (S.erase u).card + 1 := by
      by_cases hu : u ∈ S
      · rw [Finset.card_erase_add_one hu]
      · rw [Finset.erase_eq_of_notMem hu]; omega
    omega

/-- Query cost on any input is bounded above by the tree depth. -/
theorem cost_le_depth {I O : Type*} (T : DTree I Bool O) (σ : I → Bool) :
    T.cost σ ≤ T.depth := by
  induction T with
  | leaf _ => simp
  | node u k ih =>
    rw [DTree.cost_node, DTree.depth_node]
    exact Nat.add_le_add_left
      ((ih (σ u)).trans (Finset.le_sup (f := fun b : Bool ↦ (k b).depth) (Finset.mem_univ (σ u))))
      1

/-- Every decision-tree refutation of `phpCNF (n + 1) n` has depth at least `n`. -/
theorem phpCNF_dtreeRefutation_depthLowerBound (n : ℕ)
    (T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n)))
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) :
    n ≤ T.depth := by
  let i0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let σ := phpCriticalAssign n i0
  let S : Finset (Fin ((n + 1) * n)) := Finset.univ.image (phpVar (n + 1) n i0)
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ hEq
      exact (phpVar_eq_iff.mp hEq).2
  have hsens : ∀ v ∈ S, T.eval (Function.update σ v (!σ v)) ≠ T.eval σ := by
    intro v hv heq
    rw [Finset.mem_image] at hv
    rcases hv with ⟨j, _, rfl⟩
    have hval : T.eval σ = phpPigeonClause (n + 1) n i0 :=
      eval_criticalAssign_eq_phpPigeonClause n hT i0
    have hfalse := ((isDTreeCNFRefutation_iff.mp hT)
      (Function.update σ (phpVar (n + 1) n i0 j) (!σ (phpVar (n + 1) n i0 j)))).2
    rw [heq, hval, evalClause_eq_false_iff] at hfalse
    have hl := hfalse (Literal.mk (phpVar (n + 1) n i0 j) true)
      (mem_phpPigeonClause_iff.mpr ⟨j, rfl⟩)
    have hzero : σ (phpVar (n + 1) n i0 j) = false := by
      simp [σ]
    simp [Literal.eval_mk_true, hzero] at hl
  calc
    n = S.card := hcard.symm
    _ ≤ T.cost σ := card_sensitive_le_cost T σ S hsens
    _ ≤ T.depth := cost_le_depth T σ

/-- Counts the leaves of a Boolean decision tree whose label satisfies a predicate `P`. -/
noncomputable def countLeafPred {I O : Type*} (P : O → Prop) : DTree I Bool O → ℕ
  | .leaf o => by classical exact if P o then 1 else 0
  | .node _ k => countLeafPred P (k false) + countLeafPred P (k true)

/-- Definitional leaf equation for `countLeafPred`. -/
theorem countLeafPred_leaf {I O : Type*} (P : O → Prop) (o : O) [Decidable (P o)] :
    countLeafPred P (.leaf o : DTree I Bool O) = if P o then 1 else 0 := by
  by_cases h : P o
  · unfold countLeafPred
    classical
    simp [h]
  · unfold countLeafPred
    classical
    simp [h]

/-- Definitional node equation for `countLeafPred`. -/
@[simp, grind =] theorem countLeafPred_node {I O : Type*} (P : O → Prop) (i : I)
    (k : Bool → DTree I Bool O) :
    countLeafPred P (.node i k) = countLeafPred P (k false) + countLeafPred P (k true) := by rfl

/-- Partition identity: leaves satisfying `P` and leaves violating `P` sum to `T.numLeaves`. -/
theorem countLeafPred_add_not {I O : Type*} (P : O → Prop) (T : DTree I Bool O) :
    countLeafPred P T + countLeafPred (fun o ↦ ¬ P o) T = T.numLeaves := by
  induction T with
  | leaf o =>
    classical
    rw [countLeafPred_leaf, countLeafPred_leaf, DTree.numLeaves_leaf]
    split_ifs <;> omega
  | node i k ih =>
    rw [countLeafPred_node, countLeafPred_node, DTree.numLeaves_node, Fintype.sum_bool]
    have h0 := ih false
    have h1 := ih true
    omega

/-- `countLeafPred P T` is at most `T.numLeaves`. -/
theorem countLeafPred_le_numLeaves {I O : Type*} (P : O → Prop) (T : DTree I Bool O) :
    countLeafPred P T ≤ T.numLeaves := by
  have := countLeafPred_add_not P T
  omega

/-- If `T.eval σ` satisfies `P`, then at least one leaf of `T` satisfies `P`. -/
theorem one_le_countLeafPred_of_eval {I O : Type*} (P : O → Prop) (T : DTree I Bool O)
    (σ : I → Bool) (h : P (T.eval σ)) :
    1 ≤ countLeafPred P T := by
  induction T with
  | leaf o =>
    classical
    rw [DTree.eval_leaf] at h
    rw [countLeafPred_leaf]
    split_ifs
    exact le_rfl
  | node i k ih =>
    rw [DTree.eval_node] at h
    rw [countLeafPred_node]
    cases hb : σ i
    · rw [hb] at h
      have := ih false h
      omega
    · rw [hb] at h
      have := ih true h
      omega

/-- A partial injective pigeon-to-hole matching `M ⊆ Fin (n + 1) × Fin n`. -/
def IsPHPMatching (n : ℕ) (M : Finset (Fin (n + 1) × Fin n)) : Prop :=
  (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧
  (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)

/-- Definitional unfolding of `IsPHPMatching`. -/
theorem isPHPMatching_def (n : ℕ) (M : Finset (Fin (n + 1) × Fin n)) :
    IsPHPMatching n M =
      ((∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧
      (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)) := by rfl

/-- Logical equivalence for `IsPHPMatching`. -/
theorem isPHPMatching_iff {n : ℕ} {M : Finset (Fin (n + 1) × Fin n)} :
    IsPHPMatching n M ↔
      ((∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧
      (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)) := by exact Iff.rfl

/-- The empty matching satisfies `IsPHPMatching`. -/
theorem isPHPMatching_empty (n : ℕ) : IsPHPMatching n ∅ := by
  rw [isPHPMatching_def]
  exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- Any singleton pair forms a valid `IsPHPMatching`. -/
theorem isPHPMatching_singleton (n : ℕ) (p : Fin (n + 1) × Fin n) :
    IsPHPMatching n {p} := by
  rw [isPHPMatching_def]
  refine ⟨fun p₁ h₁ p₂ h₂ _ ↦ ?_, fun p₁ h₁ p₂ h₂ _ ↦ ?_⟩ <;>
    · rw [Finset.mem_singleton] at h₁ h₂
      rw [h₁, h₂]

/-- Non-trivial 2-pair partial matching witness for `IsPHPMatching 2`. -/
private theorem isPHPMatching_two_witness :
    IsPHPMatching 2 {((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (1 : Fin 2))} := by
  rw [isPHPMatching_iff]
  refine ⟨fun p₁ h₁ p₂ h₂ hfst ↦ ?_, fun p₁ h₁ p₂ h₂ hsnd ↦ ?_⟩ <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · first | exact absurd hfst (by decide) | exact absurd hsnd (by decide)
      · first | exact absurd hfst (by decide) | exact absurd hsnd (by decide)
      · rfl

/-- Available holes for pigeon `i` under matching `M` and forbidden edge set `F`. -/
def phpAvailHoles (n : ℕ) (M F : Finset (Fin (n + 1) × Fin n)) (i : Fin (n + 1)) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (∀ i' : Fin (n + 1), (i', j) ∉ M) ∧ (i, j) ∉ F

/-- Definitional unfolding of `phpAvailHoles`. -/
theorem phpAvailHoles_def (n : ℕ) (M F : Finset (Fin (n + 1) × Fin n)) (i : Fin (n + 1)) :
    phpAvailHoles n M F i =
      Finset.univ.filter (fun j ↦ (∀ i' : Fin (n + 1), (i', j) ∉ M) ∧ (i, j) ∉ F) := by rfl

/-- Membership characterization for `phpAvailHoles`. -/
@[simp, grind =] theorem mem_phpAvailHoles {n : ℕ} {M F : Finset (Fin (n + 1) × Fin n)}
    {i : Fin (n + 1)} {j : Fin n} :
    j ∈ phpAvailHoles n M F i ↔ (∀ i' : Fin (n + 1), (i', j) ∉ M) ∧ (i, j) ∉ F := by
  simp [phpAvailHoles]

private theorem two_pow_le_countPigeonLeaves_aux (n : ℕ)
    (T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n))) :
    ∀ (M F : Finset (Fin (n + 1) × Fin n)) (k : ℕ),
      IsPHPMatching n M →
      Disjoint M F →
      (∀ i : Fin (n + 1), (∀ j : Fin n, (i, j) ∉ M) → k ≤ (phpAvailHoles n M F i).card) →
      (∀ σ : Fin ((n + 1) * n) → Bool,
        (∀ p ∈ M, σ (phpVar (n + 1) n p.1 p.2) = true) →
        (∀ p ∈ F, σ (phpVar (n + 1) n p.1 p.2) = false) →
        T.eval σ ∈ phpCNF (n + 1) n ∧ evalClause (T.eval σ) σ = false) →
      2 ^ k ≤ countLeafPred (fun C ↦ ∃ i : Fin (n + 1), C = phpPigeonClause (n + 1) n i) T := by
  induction T with
  | leaf C =>
    intro M F k hM hdisj havail href
    let σM : Fin ((n + 1) * n) → Bool := fun v ↦ decide (finProdFinEquiv.symm v ∈ M)
    have hσM_M : ∀ p ∈ M, σM (phpVar (n + 1) n p.1 p.2) = true := by
      intro p hp
      simp only [σM, phpVar_def, Equiv.symm_apply_apply, decide_eq_true_eq]
      exact hp
    have hσM_F : ∀ p ∈ F, σM (phpVar (n + 1) n p.1 p.2) = false := by
      intro p hp
      have hnot : p ∉ M := Finset.disjoint_right.mp hdisj hp
      simp only [σM, phpVar_def, Equiv.symm_apply_apply, decide_eq_false_iff_not]
      exact hnot
    obtain ⟨hCmem, hCfalse⟩ := href σM hσM_M hσM_F
    rw [DTree.eval_leaf] at hCmem hCfalse
    rw [mem_phpCNF_iff] at hCmem
    rcases hCmem with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hne, rfl⟩
    · have hunmatched : ∀ j : Fin n, (i, j) ∉ M := by
        intro j hij
        rw [evalClause_eq_false_iff] at hCfalse
        have hl := hCfalse (Literal.mk (phpVar (n + 1) n i j) true)
          (mem_phpPigeonClause_iff.mpr ⟨j, rfl⟩)
        simp [Literal.eval_mk_true, hσM_M (i, j) hij] at hl
      have hk0 : k = 0 := by
        by_contra hne0
        have hpos : 0 < (phpAvailHoles n M F i).card :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hne0) (havail i hunmatched)
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        rw [mem_phpAvailHoles] at hj
        let σ' : Fin ((n + 1) * n) → Bool :=
          fun v ↦ decide (finProdFinEquiv.symm v ∈ insert (i, j) M)
        have hσ'_M : ∀ p ∈ M, σ' (phpVar (n + 1) n p.1 p.2) = true := by
          intro p hp
          simp only [σ', phpVar_def, Equiv.symm_apply_apply, decide_eq_true_eq]
          exact Finset.mem_insert_of_mem hp
        have hσ'_F : ∀ p ∈ F, σ' (phpVar (n + 1) n p.1 p.2) = false := by
          intro p hp
          have hnotM : p ∉ M := Finset.disjoint_right.mp hdisj hp
          have hneij : p ≠ (i, j) := fun heq ↦ hj.2 (heq ▸ hp)
          simp only [σ', phpVar_def, Equiv.symm_apply_apply, decide_eq_false_iff_not,
            Finset.mem_insert, not_or]
          exact ⟨hneij, hnotM⟩
        have hfalse' := (href σ' hσ'_M hσ'_F).2
        rw [DTree.eval_leaf, evalClause_eq_false_iff] at hfalse'
        have hl := hfalse' (Literal.mk (phpVar (n + 1) n i j) true)
          (mem_phpPigeonClause_iff.mpr ⟨j, rfl⟩)
        simp only [Literal.eval_mk_true] at hl
        simp only [σ', phpVar_def, Equiv.symm_apply_apply, decide_eq_false_iff_not,
          Finset.mem_insert, not_or] at hl
        exact hl.1 trivial
      subst hk0
      classical
      rw [countLeafPred_leaf]
      have hex : ∃ i' : Fin (n + 1), phpPigeonClause (n + 1) n i = phpPigeonClause (n + 1) n i' :=
        ⟨i, rfl⟩
      split_ifs
      norm_num
    · rw [evalClause_eq_false_iff] at hCfalse
      have h1 := hCfalse (Literal.mk (phpVar (n + 1) n i₁ j) false)
        (mem_phpHoleClause_iff.mpr (Or.inl rfl))
      have h2 := hCfalse (Literal.mk (phpVar (n + 1) n i₂ j) false)
        (mem_phpHoleClause_iff.mpr (Or.inr rfl))
      simp only [Literal.eval_mk_false, Bool.not_eq_false'] at h1 h2
      simp only [σM, phpVar_def, Equiv.symm_apply_apply, decide_eq_true_eq] at h1 h2
      have hEq := hM.2 (i₁, j) h1 (i₂, j) h2 rfl
      exact absurd (congrArg Prod.fst hEq) hne
  | node v br ih =>
    intro M F k hM hdisj havail href
    rw [countLeafPred_node]
    let p : Fin (n + 1) × Fin n := finProdFinEquiv.symm v
    have hv : v = phpVar (n + 1) n p.1 p.2 := by
      rw [phpVar_def]
      exact (finProdFinEquiv.apply_symm_apply v).symm
    by_cases hpM : p ∈ M
    · have htrue := ih true M F k hM hdisj havail (fun σ hσM hσF ↦ by
        have hsv : σ v = true := by rw [hv]; exact hσM p hpM
        simpa [DTree.eval_node, hsv] using href σ hσM hσF)
      omega
    · by_cases hpF : p ∈ F
      · have hfalse := ih false M F k hM hdisj havail (fun σ hσM hσF ↦ by
          have hsv : σ v = false := by rw [hv]; exact hσF p hpF
          simpa [DTree.eval_node, hsv] using href σ hσM hσF)
        omega
      · by_cases hmatch : (∃ j' : Fin n, (p.1, j') ∈ M) ∨ (∃ i' : Fin (n + 1), (i', p.2) ∈ M)
        · have hdisj' : Disjoint M (insert p F) :=
            Finset.disjoint_insert_right.mpr ⟨hpM, hdisj⟩
          have havail' : ∀ i : Fin (n + 1), (∀ j : Fin n, (i, j) ∉ M) →
              k ≤ (phpAvailHoles n M (insert p F) i).card := by
            intro i hi
            have hEq : phpAvailHoles n M (insert p F) i = phpAvailHoles n M F i := by
              ext j
              simp only [mem_phpAvailHoles, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
              · rintro ⟨h1, h2⟩
                refine ⟨h1, ?_, h2⟩
                intro hEqp
                rcases hmatch with ⟨j', hj'⟩ | ⟨i', hi'⟩
                · have hiEq : i = p.1 := congrArg Prod.fst hEqp
                  exact hi j' (hiEq ▸ hj')
                · have hjEq : j = p.2 := congrArg Prod.snd hEqp
                  exact h1 i' (hjEq ▸ hi')
            rw [hEq]
            exact havail i hi
          have hfalse := ih false M (insert p F) k hM hdisj' havail' (fun σ hσM hσF ↦ by
            have hsv : σ v = false := by
              rw [hv]
              exact hσF p (Finset.mem_insert_self p F)
            have hσF' : ∀ q ∈ F, σ (phpVar (n + 1) n q.1 q.2) = false :=
              fun q hq ↦ hσF q (Finset.mem_insert_of_mem hq)
            simpa [DTree.eval_node, hsv] using href σ hσM hσF')
          omega
        · push Not at hmatch
          rcases hmatch with ⟨hp1_free, hp2_free⟩
          cases k with
          | zero =>
            have hdisj' : Disjoint M (insert p F) :=
              Finset.disjoint_insert_right.mpr ⟨hpM, hdisj⟩
            have hfalse := ih false M (insert p F) 0 hM hdisj'
              (fun _ _ ↦ Nat.zero_le _) (fun σ hσM hσF ↦ by
                have hsv : σ v = false := by
                  rw [hv]; exact hσF p (Finset.mem_insert_self p F)
                have hσF' : ∀ q ∈ F, σ (phpVar (n + 1) n q.1 q.2) = false :=
                  fun q hq ↦ hσF q (Finset.mem_insert_of_mem hq)
                simpa [DTree.eval_node, hsv] using href σ hσM hσF')
            omega
          | succ k' =>
            have hM' : IsPHPMatching n (insert p M) := by
              refine ⟨?_, ?_⟩
              · intro q₁ hq₁ q₂ hq₂ hfst
                rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
                rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
                · rfl
                · exfalso; exact hp1_free q₂.2 (hfst.symm ▸ hq₂')
                · exfalso; exact hp1_free q₁.2 (hfst ▸ hq₁')
                · exact hM.1 q₁ hq₁' q₂ hq₂' hfst
              · intro q₁ hq₁ q₂ hq₂ hsnd
                rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
                rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
                · rfl
                · exfalso; exact hp2_free q₂.1 (hsnd.symm ▸ hq₂')
                · exfalso; exact hp2_free q₁.1 (hsnd ▸ hq₁')
                · exact hM.2 q₁ hq₁' q₂ hq₂' hsnd
            have hdisj_t : Disjoint (insert p M) F :=
              Finset.disjoint_insert_left.mpr ⟨hpF, hdisj⟩
            have havail_t : ∀ i : Fin (n + 1), (∀ j : Fin n, (i, j) ∉ insert p M) →
                k' ≤ (phpAvailHoles n (insert p M) F i).card := by
              intro i hi
              have hiM : ∀ j : Fin n, (i, j) ∉ M :=
                fun j hj ↦ hi j (Finset.mem_insert_of_mem hj)
              have hsub : (phpAvailHoles n M F i).erase p.2 ⊆
                  phpAvailHoles n (insert p M) F i := by
                intro j hj
                rw [Finset.mem_erase, mem_phpAvailHoles] at hj
                rw [mem_phpAvailHoles]
                refine ⟨fun i' hmem ↦ ?_, hj.2.2⟩
                rcases Finset.mem_insert.mp hmem with hEq | hmemM
                · exact hj.1 (congrArg Prod.snd hEq)
                · exact hj.2.1 i' hmemM
              have hle : (phpAvailHoles n M F i).card - 1 ≤
                  ((phpAvailHoles n M F i).erase p.2).card :=
                Finset.pred_card_le_card_erase
              have hk := havail i hiM
              have hcard_le := Finset.card_le_card hsub
              omega
            have htrue := ih true (insert p M) F k' hM' hdisj_t havail_t (fun σ hσM hσF ↦ by
              have hsv : σ v = true := by
                rw [hv]; exact hσM p (Finset.mem_insert_self p M)
              have hσM' : ∀ q ∈ M, σ (phpVar (n + 1) n q.1 q.2) = true :=
                fun q hq ↦ hσM q (Finset.mem_insert_of_mem hq)
              simpa [DTree.eval_node, hsv] using href σ hσM' hσF)
            have hdisj_f : Disjoint M (insert p F) :=
              Finset.disjoint_insert_right.mpr ⟨hpM, hdisj⟩
            have havail_f : ∀ i : Fin (n + 1), (∀ j : Fin n, (i, j) ∉ M) →
                k' ≤ (phpAvailHoles n M (insert p F) i).card := by
              intro i hi
              have hsub : (phpAvailHoles n M F i).erase p.2 ⊆
                  phpAvailHoles n M (insert p F) i := by
                intro j hj
                rw [Finset.mem_erase, mem_phpAvailHoles] at hj
                rw [mem_phpAvailHoles]
                refine ⟨hj.2.1, fun hmem ↦ ?_⟩
                rcases Finset.mem_insert.mp hmem with hEq | hmemF
                · exact hj.1 (congrArg Prod.snd hEq)
                · exact hj.2.2 hmemF
              have hle : (phpAvailHoles n M F i).card - 1 ≤
                  ((phpAvailHoles n M F i).erase p.2).card :=
                Finset.pred_card_le_card_erase
              have hk := havail i hi
              have hcard_le := Finset.card_le_card hsub
              omega
            have hfalse := ih false M (insert p F) k' hM hdisj_f havail_f (fun σ hσM hσF ↦ by
              have hsv : σ v = false := by
                rw [hv]; exact hσF p (Finset.mem_insert_self p F)
              have hσF' : ∀ q ∈ F, σ (phpVar (n + 1) n q.1 q.2) = false :=
                fun q hq ↦ hσF q (Finset.mem_insert_of_mem hq)
              simpa [DTree.eval_node, hsv] using href σ hσM hσF')
            rw [pow_succ']
            omega

/-- Every decision-tree refutation of `phpCNF (n + 1) n` contains at least `2 ^ n` leaves labeled
by pigeon clauses `phpPigeonClause (n + 1) n i`. -/
theorem two_pow_le_countPigeonLeaves_of_refutation (n : ℕ)
    (T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n)))
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) :
    2 ^ n ≤ countLeafPred (fun C ↦ ∃ i : Fin (n + 1), C = phpPigeonClause (n + 1) n i) T := by
  apply two_pow_le_countPigeonLeaves_aux n T ∅ ∅ n
  · exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  · simp
  · intro i _
    have hEq : phpAvailHoles n ∅ ∅ i = Finset.univ := by
      ext j
      simp
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · intro σ _ _
    exact (isDTreeCNFRefutation_iff.mp hT) σ

/-- Exponential leaf lower bound for decision-tree refutations of the propositional pigeonhole
principle `phpCNF (n + 1) n`: every false-clause decision-tree refutation has at least `2 ^ n`
leaves (and in particular at least `n + 1` leaves). -/
theorem phpPigeonClause_dtreeRefutation_leafLowerBound (n : ℕ)
    (T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n)))
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) :
    2 ^ n ≤ T.numLeaves :=
  (two_pow_le_countPigeonLeaves_of_refutation n T hT).trans (countLeafPred_le_numLeaves _ T)

/-- Strengthened leaf lower bound for `1 ≤ n`: every decision-tree refutation of
`phpCNF (n + 1) n` has at least `2 ^ n + 1` leaves (accounting for at least `2 ^ n` pigeon-clause
leaves and at least one hole-clause leaf hit by the all-true assignment). -/
theorem phpCNF_dtreeRefutation_leafLowerBound_of_pos {n : ℕ} (hn : 1 ≤ n)
    (T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n)))
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) :
    2 ^ n + 1 ≤ T.numLeaves := by
  let P : Clause ((n + 1) * n) → Prop :=
    fun C ↦ ∃ i : Fin (n + 1), C = phpPigeonClause (n + 1) n i
  have hpig : 2 ^ n ≤ countLeafPred P T :=
    two_pow_le_countPigeonLeaves_of_refutation n T hT
  have hhole : 1 ≤ countLeafPred (fun C ↦ ¬ P C) T := by
    apply one_le_countLeafPred_of_eval (fun C ↦ ¬ P C) T (fun _ ↦ true)
    rintro ⟨i, hi⟩
    have hfalse := ((isDTreeCNFRefutation_iff.mp hT) (fun _ ↦ true)).2
    rw [hi, evalClause_eq_false_iff] at hfalse
    have hl := hfalse (Literal.mk (phpVar (n + 1) n i ⟨0, hn⟩) true)
      (mem_phpPigeonClause_iff.mpr ⟨⟨0, hn⟩, rfl⟩)
    simp [Literal.eval_mk_true] at hl
  have hpart := countLeafPred_add_not P T
  omega

/-- Exponential edge lower bound for decision-tree refutations of `phpCNF (n + 1) n` when
`1 ≤ n`: every refutation has at least `2 ^ (n + 1)` edges. -/
theorem phpCNF_dtreeRefutation_edgeLowerBound_of_pos {n : ℕ} (hn : 1 ≤ n)
    (T : DTree (Fin ((n + 1) * n)) Bool (Clause ((n + 1) * n)))
    (hT : IsDTreeCNFRefutation (phpCNF (n + 1) n) T) :
    2 ^ (n + 1) ≤ T.numEdges := by
  have hleaves := phpCNF_dtreeRefutation_leafLowerBound_of_pos hn T hT
  have hedges := numEdges_add_two_eq_two_mul_numLeaves T
  rw [pow_succ']
  omega

end PigeonholeLowerBounds

/-! ### 4. Exact Optimal `PHP_1^2` Decision-Tree Refutation Witness -/

section PHPTwoToOneWitness

/-- Explicit 3-leaf, 4-edge, depth-2 read-once Boolean decision tree refuting
`ProofComplexity.phpCNF 2 1` (two pigeons into one hole). -/
def phpTwoToOneTree : DTree (Fin (2 * 1)) Bool (Clause (2 * 1)) :=
  .node (phpVar 2 1 0 0) fun b₀ ↦
    if b₀ then
      .node (phpVar 2 1 1 0) fun b₁ ↦
        if b₁ then .leaf (phpHoleClause 2 1 0 1 0)
        else .leaf (phpPigeonClause 2 1 1)
    else
      .leaf (phpPigeonClause 2 1 0)

/-- Definitional unfolding of `phpTwoToOneTree`. -/
theorem phpTwoToOneTree_def :
    phpTwoToOneTree =
      .node (phpVar 2 1 0 0) fun b₀ ↦
        if b₀ then
          .node (phpVar 2 1 1 0) fun b₁ ↦
            if b₁ then .leaf (phpHoleClause 2 1 0 1 0)
            else .leaf (phpPigeonClause 2 1 1)
        else
          .leaf (phpPigeonClause 2 1 0) := by rfl

/-- `phpTwoToOneTree` is a valid false-clause decision-tree refutation of `phpCNF 2 1`. -/
theorem isDTreeCNFRefutation_phpTwoToOneTree :
    IsDTreeCNFRefutation (phpCNF 2 1) phpTwoToOneTree := by
  rw [isDTreeCNFRefutation_iff]
  intro σ
  cases h0 : σ (phpVar 2 1 0 0)
  · refine ⟨?_, ?_⟩
    · simp only [phpTwoToOneTree, DTree.eval_node, h0, Bool.false_eq_true, ↓reduceIte,
        DTree.eval_leaf]
      exact mem_phpCNF_iff.mpr (Or.inl ⟨0, rfl⟩)
    · simp only [phpTwoToOneTree, DTree.eval_node, h0, Bool.false_eq_true, ↓reduceIte,
        DTree.eval_leaf, evalClause_eq_false_iff]
      intro l hl
      rw [mem_phpPigeonClause_iff] at hl
      rcases hl with ⟨j, rfl⟩
      fin_cases j
      simp [Literal.eval_mk_true, h0]
  · cases h1 : σ (phpVar 2 1 1 0)
    · refine ⟨?_, ?_⟩
      · simp only [phpTwoToOneTree, DTree.eval_node, h0, ↓reduceIte, h1, Bool.false_eq_true,
          DTree.eval_leaf]
        exact mem_phpCNF_iff.mpr (Or.inl ⟨1, rfl⟩)
      · simp only [phpTwoToOneTree, DTree.eval_node, h0, ↓reduceIte, h1, Bool.false_eq_true,
          DTree.eval_leaf, evalClause_eq_false_iff]
        intro l hl
        rw [mem_phpPigeonClause_iff] at hl
        rcases hl with ⟨j, rfl⟩
        fin_cases j
        simp [Literal.eval_mk_true, h1]
    · refine ⟨?_, ?_⟩
      · simp only [phpTwoToOneTree, DTree.eval_node, h0, ↓reduceIte, h1, DTree.eval_leaf]
        exact mem_phpCNF_iff.mpr (Or.inr ⟨0, 1, 0, by decide, rfl⟩)
      · simp only [phpTwoToOneTree, DTree.eval_node, h0, ↓reduceIte, h1, DTree.eval_leaf,
          evalClause_eq_false_iff]
        intro l hl
        rw [mem_phpHoleClause_iff] at hl
        rcases hl with rfl | rfl
        · simp [Literal.eval_mk_false, h0]
        · simp [Literal.eval_mk_false, h1]

/-- `phpTwoToOneTree` is read-once. -/
theorem isReadOnce_phpTwoToOneTree : phpTwoToOneTree.IsReadOnce := by
  rw [DTree.isReadOnce_def, phpTwoToOneTree, DTree.readOnce_node]
  refine ⟨by simp, fun b₀ ↦ ?_⟩
  cases b₀
  · simp
  · simp only [↓reduceIte, DTree.readOnce_node, Finset.mem_insert, Finset.notMem_empty, or_false]
    refine ⟨?_, fun b₁ ↦ ?_⟩
    · intro hEq
      have h01 : (1 : Fin 2) = 0 := (phpVar_eq_iff.mp hEq).1
      exact absurd h01 (by decide)
    · cases b₁ <;> simp

/-- Exact leaf count of `phpTwoToOneTree`: 3 leaves. -/
@[simp, grind =] theorem numLeaves_phpTwoToOneTree : phpTwoToOneTree.numLeaves = 3 := by
  simp [phpTwoToOneTree]

/-- Exact edge count of `phpTwoToOneTree`: 4 edges. -/
@[simp, grind =] theorem numEdges_phpTwoToOneTree : phpTwoToOneTree.numEdges = 4 := by
  simp [phpTwoToOneTree, DTree.numEdges_node, DTree.numEdges_leaf]

/-- Exact query depth of `phpTwoToOneTree`: depth 2. -/
@[simp, grind =] theorem depth_phpTwoToOneTree : phpTwoToOneTree.depth = 2 := by
  simp only [phpTwoToOneTree, DTree.depth_node]
  have h1 : (Finset.univ.sup fun b₁ : Bool ↦
      (if b₁ then (DTree.leaf (phpHoleClause 2 1 0 1 0) :
          DTree (Fin (2 * 1)) Bool (Clause (2 * 1)))
        else DTree.leaf (phpPigeonClause 2 1 1)).depth) = 0 := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro b₁ _
      cases b₁ <;> simp
    · exact Nat.zero_le _
  have h2 : (Finset.univ.sup fun b₀ : Bool ↦
      (if b₀ then DTree.node (phpVar 2 1 1 0) fun b₁ : Bool ↦
          if b₁ then DTree.leaf (phpHoleClause 2 1 0 1 0)
          else DTree.leaf (phpPigeonClause 2 1 1)
        else DTree.leaf (phpPigeonClause 2 1 0)).depth) = 1 := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro b₀ _
      cases b₀
      · simp
      · simp only [↓reduceIte, DTree.depth_node, h1]
        norm_num
    · have ht := Finset.le_sup
        (f := fun b₀ : Bool ↦
          (if b₀ then DTree.node (phpVar 2 1 1 0) fun b₁ : Bool ↦
              if b₁ then DTree.leaf (phpHoleClause 2 1 0 1 0)
              else DTree.leaf (phpPigeonClause 2 1 1)
            else DTree.leaf (phpPigeonClause 2 1 0)).depth)
        (Finset.mem_univ true)
      simp only [↓reduceIte, DTree.depth_node] at ht
      rw [h1] at ht
      exact ht
  rw [h2]

/-- Exact `PHP_1^2` decision-tree refutation witness: there exists a read-once false-clause
decision-tree refutation of `ProofComplexity.phpCNF 2 1` with 3 leaves, 4 edges, and depth 2. -/
private theorem phpTwoToOne_dtreeRefutation_witness :
    ∃ T : DTree (Fin (2 * 1)) Bool (Clause (2 * 1)),
      IsDTreeCNFRefutation (phpCNF 2 1) T ∧
        T.IsReadOnce ∧ T.numLeaves = 3 ∧ T.numEdges = 4 ∧ T.depth = 2 :=
  ⟨phpTwoToOneTree, isDTreeCNFRefutation_phpTwoToOneTree, isReadOnce_phpTwoToOneTree,
    numLeaves_phpTwoToOneTree, numEdges_phpTwoToOneTree, depth_phpTwoToOneTree⟩

/-- Optimality of `phpTwoToOneTree`: every decision-tree refutation of `phpCNF 2 1` requires at
least 3 leaves, 4 edges, and query depth 2. -/
theorem phpTwoToOne_dtreeRefutation_optimal
    (T : DTree (Fin (2 * 1)) Bool (Clause (2 * 1)))
    (hT : IsDTreeCNFRefutation (phpCNF 2 1) T) :
    3 ≤ T.numLeaves ∧ 4 ≤ T.numEdges ∧ 2 ≤ T.depth := by
  have hleaves : 3 ≤ T.numLeaves := by
    simpa using phpCNF_dtreeRefutation_leafLowerBound_of_pos (n := 1) le_rfl T hT
  have hedges : 4 ≤ T.numEdges := by
    simpa using phpCNF_dtreeRefutation_edgeLowerBound_of_pos (n := 1) le_rfl T hT
  have hdepth : 2 ≤ T.depth := by
    let σ : Fin (2 * 1) → Bool := fun _ ↦ true
    let v0 := phpVar 2 1 0 0
    let v1 := phpVar 2 1 1 0
    have hne01 : v0 ≠ v1 := by
      intro hEq
      have h01 : (0 : Fin 2) = 1 := (phpVar_eq_iff.mp hEq).1
      exact absurd h01 (by decide)
    have hmem_all := ((isDTreeCNFRefutation_iff.mp hT) σ).1
    have hfalse_all := ((isDTreeCNFRefutation_iff.mp hT) σ).2
    rw [mem_phpCNF_iff] at hmem_all
    have hhole : ∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧ T.eval σ = phpHoleClause 2 1 i₁ i₂ 0 := by
      rcases hmem_all with ⟨i, hi⟩ | ⟨i₁, i₂, j, hne, hEq⟩
      · exfalso
        rw [hi, evalClause_eq_false_iff] at hfalse_all
        have hl := hfalse_all (Literal.mk (phpVar 2 1 i 0) true)
          (mem_phpPigeonClause_iff.mpr ⟨0, rfl⟩)
        simp [Literal.eval_mk_true, σ] at hl
      · fin_cases j
        exact ⟨i₁, i₂, hne, hEq⟩
    rcases hhole with ⟨i₁, i₂, hne, heval⟩
    let S : Finset (Fin (2 * 1)) := {v0, v1}
    have hcard : S.card = 2 := Finset.card_pair hne01
    have hsens : ∀ v ∈ S, T.eval (Function.update σ v (!σ v)) ≠ T.eval σ := by
      intro v hv hEq
      have hfalse' := ((isDTreeCNFRefutation_iff.mp hT) (Function.update σ v (!σ v))).2
      rw [hEq, heval, evalClause_eq_false_iff] at hfalse'
      have hmemv : Literal.mk v false ∈ phpHoleClause 2 1 i₁ i₂ 0 := by
        rw [mem_phpHoleClause_iff]
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
        fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hne
        · rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rcases hv with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact absurd rfl hne
      have hl := hfalse' (Literal.mk v false) hmemv
      simp [Literal.eval_mk_false, σ] at hl
    calc
      2 = S.card := hcard.symm
      _ ≤ T.cost σ := card_sensitive_le_cost T σ S hsens
      _ ≤ T.depth := cost_le_depth T σ
  exact ⟨hleaves, hedges, hdepth⟩

/-- Concrete `ReadOnceDTreeRefutationProof` witness for `PHP_1^2`. -/
def phpTwoToOneProof : ReadOnceDTreeRefutationProof where
  numVars := 2 * 1
  formula := phpCNF 2 1
  tree := phpTwoToOneTree
  isRefutation := isDTreeCNFRefutation_phpTwoToOneTree
  readOnce := isReadOnce_phpTwoToOneTree

/-- Variable count of `phpTwoToOneProof`. -/
@[simp, grind =] theorem phpTwoToOneProof_numVars : phpTwoToOneProof.numVars = 2 * 1 := by rfl

/-- `phpTwoToOneProof` maps under `readOnceDTreeRefutationProofMap` to `⟨2 * 1, phpCNF 2 1⟩`. -/
theorem readOnceDTreeRefutationProofMap_phpTwoToOneProof :
    readOnceDTreeRefutationProofMap phpTwoToOneProof = ⟨2 * 1, phpCNF 2 1⟩ := by rfl

/-- Concrete `ReadOnceForallTreeProof` witness falsifying `existsForallEqQCNF`. -/
def existsForallEqProof : ReadOnceForallTreeProof where
  formula := existsForallEqQCNF
  trees := fun v : Fin 2 ↦ if v = 1 then negDictatorZeroTree else .leaf false
  isWinning := exists_readOnceForallTreeStrategy_alternating_witness.1

end PHPTwoToOneWitness

end PaperLib.Computability.ProofComplexity
