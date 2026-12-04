module

public import PaperLib.Computability.DecisionTree.Ensemble
public import PaperLib.Computability.ProofComplexity.QBFGame

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# Decision-Tree CNF Refutations, Quantifier-Prefix Duality, and QBF Game Strategies

This module bridges Boolean query trees (`QueryComplexity.DTree`, `QueryComplexity.DTree.numEdges`,
`QueryComplexity.DTree.ReadOnce`, `QueryComplexity.DTree.paths`) with prenex quantified Boolean
formulas (`PaperLib.ProofComplexity.Quantifier`, `PaperLib.ProofComplexity.Quantifier.dual`,
`PaperLib.ProofComplexity.QuantifierPrefix`, `PaperLib.ProofComplexity.Clause`,
`PaperLib.ProofComplexity.CNF`, `PaperLib.ProofComplexity.QCNF`) and their two-player
evaluation game semantics (`PaperLib.ProofComplexity.QCNF.evalFrom`,
`PaperLib.ProofComplexity.QCNF.IsTrue`, `PaperLib.ProofComplexity.QCNF.IsFalse`,
`ProofComplexity.IsForallStrategy`, `ProofComplexity.IsExistentialStrategy`).

## Main declarations

- `Computability.DTreeQBFCookReckhowInterop.IsDTreeCNFRefutation`: false-clause Boolean
  decision-tree refutations of propositional CNFs, with structural restriction predicates
  (`IsDTreeCNFRefutationUnder`) and root-to-leaf path characterization
  (`isDTreeCNFRefutation_iff_paths`).
- `Computability.DTreeQBFCookReckhowInterop.dtree_leafFalsifiedClause_certifies_unsatCNF`:
  soundness of false-clause decision-tree refutations for CNF unsatisfiability.
- `Computability.DTreeQBFCookReckhowInterop.compileListTree`,
  `Computability.DTreeQBFCookReckhowInterop.pruneDTree`: universe-polymorphic read-once tree
  compilation and redundant-query pruning without increasing leaf count, edge count, or depth.
- `Computability.DTreeQBFCookReckhowInterop.isUnsatisfiable_iff_exists_readOnce_dtreeRefutation`:
  soundness and completeness of read-once decision-tree CNF refutations.
- `Computability.DTreeQBFCookReckhowInterop.dualQuantifierPrefix`,
  `Computability.DTreeQBFCookReckhowInterop.evalPrefixFrom`,
  `Computability.DTreeQBFCookReckhowInterop.qcnf_evalFrom_deMorgan_quantifierDual_simp`:
  quantifier-prefix dualization and exact De Morgan game duality for `QCNF.evalFrom`.
- `Computability.DTreeQBFCookReckhowInterop.qcnf_allForall_isTrue_iff_tautology` and
  `Computability.DTreeQBFCookReckhowInterop.qcnf_allExists_notIsTrue_iff_unsatCNF`:
  exact specializations of `QCNF.IsTrue` to purely universal tautologies and purely existential
  unsatisfiable CNFs.
- `Computability.DTreeQBFCookReckhowInterop.DTreeRespectsBlock`,
  `Computability.DTreeQBFCookReckhowInterop.IsReadOnceForallTreeStrategy`,
  `Computability.DTreeQBFCookReckhowInterop.IsReadOnceExistentialTreeStrategy`,
  `Computability.DTreeQBFCookReckhowInterop.qcnf_isFalse_iff_exists_readOnceForallTreeStrategy`:
  soundness and completeness of read-once block-respecting decision-tree strategies for QBF
  evaluation games.

All results are proved under standard Lean axioms.
-/

public section

namespace Computability.DTreeQBFCookReckhowInterop

open QueryComplexity PaperLib.ProofComplexity ProofComplexity BooleanFunction

/-! ### 1. Decision-Tree Pruning, Compilation, and Size Bounds -/

section TreePrimitives

variable {I O : Type*}

/-- Every Boolean decision tree has at least one leaf. -/
theorem one_le_numLeaves_bool (T : DTree I Bool O) : 1 ≤ T.numLeaves := by
  induction T with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.numLeaves_node, Fintype.sum_bool]
    have h0 := ih false
    omega

/-- In a Boolean decision tree, the edge count satisfies `T.numEdges + 2 = 2 * T.numLeaves`. -/
theorem numEdges_add_two_eq_two_mul_numLeaves (T : DTree I Bool O) :
    T.numEdges + 2 = 2 * T.numLeaves := by
  have h := DTree.numEdges_eq_of_numLeaves T
  simp only [Fintype.card_bool] at h
  omega

/-- Every Boolean decision tree satisfies `T.numLeaves ≤ 2 ^ T.depth`. -/
theorem numLeaves_le_two_pow_depth (T : DTree I Bool O) : T.numLeaves ≤ 2 ^ T.depth := by
  induction T with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.numLeaves_node, DTree.depth_node, Fintype.sum_bool]
    have h1 := (ih false).trans (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (f := fun a : Bool ↦ (k a).depth) (Finset.mem_univ false)))
    have h2 := (ih true).trans (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (f := fun a : Bool ↦ (k a).depth) (Finset.mem_univ true)))
    rw [Nat.add_comm 1, pow_succ']
    omega

/-- The evaluation of `T` on any input belongs to `T.leafMultiset`. -/
theorem eval_mem_leafMultiset (T : DTree I Bool O) (x : I → Bool) :
    T.eval x ∈ T.leafMultiset := by
  induction T with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.eval_node, DTree.leafMultiset_node, Fintype.sum_bool]
    cases x i
    · exact Multiset.mem_add.mpr (Or.inr (ih false))
    · exact Multiset.mem_add.mpr (Or.inl (ih true))

/-- The cardinality of `T.leafMultiset` equals `T.numLeaves`. -/
@[simp, grind =] theorem card_leafMultiset_eq_numLeaves (T : DTree I Bool O) :
    T.leafMultiset.card = T.numLeaves := by
  induction T with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.leafMultiset_node, DTree.numLeaves_node, Fintype.sum_bool, Fintype.sum_bool,
      Multiset.card_add, ih true, ih false]

/-- Prunes redundant repeated queries from a Boolean decision tree `T` relative to a partial
assignment `ρ : I → Option Bool`, producing a read-once tree without increasing leaves, edges,
or depth. -/
def pruneDTree [DecidableEq I] : (I → Option Bool) → DTree I Bool O → DTree I Bool O
  | _, .leaf o => .leaf o
  | ρ, .node i k =>
    match ρ i with
    | some b => pruneDTree ρ (k b)
    | none => .node i fun b ↦ pruneDTree (Function.update ρ i (some b)) (k b)

/-- `pruneDTree` fixes leaf trees. -/
@[simp, grind =] theorem pruneDTree_leaf [DecidableEq I] (ρ : I → Option Bool) (o : O) :
    pruneDTree ρ (.leaf o : DTree I Bool O) = .leaf o := by rfl

/-- Node unfolding of `pruneDTree`. -/
theorem pruneDTree_node [DecidableEq I] (ρ : I → Option Bool) (i : I) (k : Bool → DTree I Bool O) :
    pruneDTree ρ (.node i k) =
      match ρ i with
      | some b => pruneDTree ρ (k b)
      | none => .node i fun b ↦ pruneDTree (Function.update ρ i (some b)) (k b) := by
  cases h : ρ i <;> simp [pruneDTree, h]

/-- Definitional unfolding of `pruneDTree`. -/
theorem pruneDTree_def [DecidableEq I] (ρ : I → Option Bool) (T : DTree I Bool O) :
    pruneDTree ρ T =
      match T with
      | .leaf o => .leaf o
      | .node i k =>
        match ρ i with
        | some b => pruneDTree ρ (k b)
        | none => .node i fun b ↦ pruneDTree (Function.update ρ i (some b)) (k b) := by
  cases T with
  | leaf o => exact pruneDTree_leaf ρ o
  | node i k => exact pruneDTree_node ρ i k

/-- `pruneDTree` preserves evaluation on all inputs consistent with `ρ`. -/
theorem eval_pruneDTree [DecidableEq I] (ρ : I → Option Bool) (T : DTree I Bool O)
    (x : I → Bool) (hρ : ∀ i b, ρ i = some b → x i = b) :
    (pruneDTree ρ T).eval x = T.eval x := by
  induction T generalizing ρ with
  | leaf o => simp
  | node i k ih =>
    rw [pruneDTree_node]
    cases h : ρ i with
    | some b =>
      have hxi : x i = b := hρ i b h
      rw [DTree.eval_node, hxi]
      exact ih b ρ hρ
    | none =>
      rw [DTree.eval_node, DTree.eval_node]
      apply ih (x i) (Function.update ρ i (some (x i)))
      intro j b hjb
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq] at hjb
        exact hjb
      · simp only [Function.update_of_ne hji] at hjb
        exact hρ j b hjb

/-- Pruning from the empty partial assignment preserves evaluation on every input. -/
@[simp, grind =] theorem eval_pruneDTree_empty [DecidableEq I] (T : DTree I Bool O)
    (x : I → Bool) :
    (pruneDTree (fun _ ↦ none) T).eval x = T.eval x :=
  eval_pruneDTree (fun _ ↦ none) T x (fun _ _ h ↦ by cases h)

/-- `pruneDTree` produces a tree satisfying `DTree.ReadOnce seen` whenever every variable in
`seen` is already assigned by `ρ`. -/
theorem readOnce_pruneDTree [DecidableEq I] (ρ : I → Option Bool) (seen : Finset I)
    (T : DTree I Bool O) (hseen : ∀ i ∈ seen, (ρ i).isSome) :
    (pruneDTree ρ T).ReadOnce seen := by
  induction T generalizing ρ seen with
  | leaf o => simp
  | node i k ih =>
    rw [pruneDTree_node]
    cases h : ρ i with
    | some b =>
      exact ih b ρ seen hseen
    | none =>
      rw [DTree.readOnce_node]
      refine ⟨?_, fun b ↦ ih b (Function.update ρ i (some b)) (insert i seen) ?_⟩
      · intro hi
        have hsome := hseen i hi
        rw [h] at hsome
        simp at hsome
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp
        · by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, hseen j hj']

/-- Pruning from the empty partial assignment always produces a read-once decision tree. -/
theorem isReadOnce_pruneDTree_empty [DecidableEq I] (T : DTree I Bool O) :
    (pruneDTree (fun _ ↦ none) T).IsReadOnce := by
  rw [DTree.isReadOnce_def]
  exact readOnce_pruneDTree (fun _ ↦ none) ∅ T (fun _ h ↦ by simp at h)

/-- `pruneDTree` never increases the number of leaves. -/
theorem numLeaves_pruneDTree_le [DecidableEq I] (ρ : I → Option Bool) (T : DTree I Bool O) :
    (pruneDTree ρ T).numLeaves ≤ T.numLeaves := by
  induction T generalizing ρ with
  | leaf o => simp
  | node i k ih =>
    rw [pruneDTree_node]
    cases h : ρ i with
    | some b =>
      rw [DTree.numLeaves_node, Fintype.sum_bool]
      cases b <;> [exact (ih false ρ).trans (Nat.le_add_left _ _);
        exact (ih true ρ).trans (Nat.le_add_right _ _)]
    | none =>
      rw [DTree.numLeaves_node, DTree.numLeaves_node, Fintype.sum_bool, Fintype.sum_bool]
      exact Nat.add_le_add (ih true _) (ih false _)

/-- `pruneDTree` never increases the number of edges. -/
theorem numEdges_pruneDTree_le [DecidableEq I] (ρ : I → Option Bool) (T : DTree I Bool O) :
    (pruneDTree ρ T).numEdges ≤ T.numEdges := by
  have h1 := numEdges_add_two_eq_two_mul_numLeaves (pruneDTree ρ T)
  have h2 := numEdges_add_two_eq_two_mul_numLeaves T
  have h3 := numLeaves_pruneDTree_le ρ T
  omega

/-- `pruneDTree` never increases the tree depth. -/
theorem depth_pruneDTree_le [DecidableEq I] (ρ : I → Option Bool) (T : DTree I Bool O) :
    (pruneDTree ρ T).depth ≤ T.depth := by
  induction T generalizing ρ with
  | leaf o => simp
  | node i k ih =>
    rw [pruneDTree_node]
    cases h : ρ i with
    | some b =>
      rw [DTree.depth_node]
      have hb := Finset.le_sup (f := fun a : Bool ↦ (k a).depth) (Finset.mem_univ b)
      exact (ih b ρ).trans (hb.trans (Nat.le_add_left _ _))
    | none =>
      rw [DTree.depth_node, DTree.depth_node]
      exact Nat.add_le_add_left (Finset.sup_le fun b _ ↦
        (ih b _).trans (Finset.le_sup (f := fun a : Bool ↦ (k a).depth) (Finset.mem_univ b))) 1

/-- Compiles a function `f : (I → Bool) → O` along an explicit list of Boolean variables `vs`,
recording observed coordinate values into `acc` and returning `f` at the leaves. -/
def compileListTree [DecidableEq I] (f : (I → Bool) → O) :
    List I → (I → Bool) → DTree I Bool O
  | [], acc => .leaf (f acc)
  | i :: rest, acc => .node i fun b ↦ compileListTree f rest (Function.update acc i b)

/-- Definitional unfolding of `compileListTree`. -/
theorem compileListTree_def [DecidableEq I] (f : (I → Bool) → O) (vs : List I) (acc : I → Bool) :
    compileListTree f vs acc =
      match vs with
      | [] => .leaf (f acc)
      | i :: rest => .node i fun b ↦ compileListTree f rest (Function.update acc i b) := by
  cases vs <;> rfl

/-- Base case of `compileListTree` on the empty variable list. -/
@[simp, grind =] theorem compileListTree_nil [DecidableEq I] (f : (I → Bool) → O)
    (acc : I → Bool) :
    compileListTree f [] acc = .leaf (f acc) := by rfl

/-- Step case of `compileListTree` on a nonempty variable list. -/
@[simp, grind =] theorem compileListTree_cons [DecidableEq I] (f : (I → Bool) → O)
    (i : I) (rest : List I) (acc : I → Bool) :
    compileListTree f (i :: rest) acc =
      .node i fun b ↦ compileListTree f rest (Function.update acc i b) := by rfl

/-- Evaluating `compileListTree f vs acc` on `σ` evaluates `f` on the assignment agreeing with
`σ` on `vs` and with `acc` outside `vs` (assuming `vs` has no duplicate variables). -/
theorem eval_compileListTree [DecidableEq I] (f : (I → Bool) → O) (vs : List I)
    (hnd : vs.Nodup) (acc σ : I → Bool) :
    (compileListTree f vs acc).eval σ = f (fun j ↦ if j ∈ vs then σ j else acc j) := by
  induction vs generalizing acc with
  | nil => simp
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    rw [compileListTree_cons, DTree.eval_node, ih hnd.2]
    congr 1
    funext j
    by_cases hjr : j ∈ rest
    · simp [hjr]
    · by_cases hji : j = i
      · subst hji; simp [hjr]
      · simp [hjr, hji]

/-- `compileListTree f vs acc` is read-once relative to `seen` when `vs` is nodup and disjoint
from `seen`. -/
theorem readOnce_compileListTree [DecidableEq I] (f : (I → Bool) → O) (vs : List I)
    (hnd : vs.Nodup) (seen : Finset I) (hdisj : ∀ i ∈ vs, i ∉ seen) (acc : I → Bool) :
    (compileListTree f vs acc).ReadOnce seen := by
  induction vs generalizing seen acc with
  | nil => simp
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    rw [compileListTree_cons, DTree.readOnce_node]
    refine ⟨hdisj i (List.mem_cons_self), fun b ↦ ih hnd.2 (insert i seen) ?_ _⟩
    intro j hj
    rw [Finset.mem_insert]
    rintro (rfl | hjs)
    · exact hnd.1 hj
    · exact hdisj j (List.mem_cons_of_mem i hj) hjs

/-- `compileListTree f vs acc` is read-once whenever `vs.Nodup`. -/
theorem isReadOnce_compileListTree [DecidableEq I] (f : (I → Bool) → O) (vs : List I)
    (hnd : vs.Nodup) (acc : I → Bool) :
    (compileListTree f vs acc).IsReadOnce := by
  rw [DTree.isReadOnce_def]
  exact readOnce_compileListTree f vs hnd ∅ (fun _ _ h ↦ by simp at h) acc

/-- The leaf count of `compileListTree f vs acc` is `2 ^ vs.length`. -/
@[simp, grind =] theorem numLeaves_compileListTree [DecidableEq I] (f : (I → Bool) → O)
    (vs : List I) (acc : I → Bool) :
    (compileListTree f vs acc).numLeaves = 2 ^ vs.length := by
  induction vs generalizing acc with
  | nil => simp
  | cons i rest ih =>
    rw [compileListTree_cons, DTree.numLeaves_node, Fintype.sum_bool, ih, ih, List.length_cons,
      pow_succ']
    omega

/-- The depth of `compileListTree f vs acc` is `vs.length`. -/
@[simp, grind =] theorem depth_compileListTree [DecidableEq I] (f : (I → Bool) → O)
    (vs : List I) (acc : I → Bool) :
    (compileListTree f vs acc).depth = vs.length := by
  induction vs generalizing acc with
  | nil => simp
  | cons i rest ih =>
    rw [compileListTree_cons, DTree.depth_node]
    have hsup : (Finset.univ.sup fun b : Bool ↦
        (compileListTree f rest (Function.update acc i b)).depth) = rest.length := by
      refine le_antisymm (Finset.sup_le fun b _ ↦ (ih _).le) ?_
      have h0 := Finset.le_sup
        (f := fun b : Bool ↦ (compileListTree f rest (Function.update acc i b)).depth)
        (Finset.mem_univ false)
      rw [ih] at h0
      exact h0
    rw [hsup, List.length_cons]
    omega

/-- Every root-to-leaf path in a read-once Boolean decision tree is satisfiable by some total
Boolean assignment. -/
theorem exists_matches_of_mem_paths_of_readOnce [DecidableEq I]
    {T : DTree I Bool O} {seen : Finset I} (hro : T.ReadOnce seen)
    {p : DTree.Path I Bool O} (hp : p ∈ T.paths [false, true]) :
    ∃ x : I → Bool, p.Matches x ∧ ∀ i ∈ seen, x i = false := by
  induction T generalizing seen p with
  | leaf o =>
    rw [DTree.paths_leaf, List.mem_singleton] at hp; subst hp
    exact ⟨fun _ ↦ false, by simp, fun _ _ ↦ rfl⟩
  | node i k ih =>
    rw [DTree.readOnce_node] at hro
    rw [DTree.paths_node, List.mem_flatMap] at hp
    rcases hp with ⟨b, _, hp'⟩
    rw [List.mem_map] at hp'
    rcases hp' with ⟨q, hq, rfl⟩
    obtain ⟨x, hqx, hxs⟩ := ih b (hro.2 b) hq
    refine ⟨Function.update x i b, ?_, fun j hj ↦ ?_⟩
    · rw [DTree.Path.matches_cons]
      refine ⟨by simp, ?_⟩
      rw [DTree.Path.matches_iff] at hqx ⊢
      intro kv hkv
      have hne : kv.1 ≠ i := by
        intro heq
        have hmem_seen : ∀ {T' : DTree I Bool O} {s : Finset I} {q' : DTree.Path I Bool O},
            T'.ReadOnce s → q' ∈ T'.paths [false, true] →
              ∀ kv' ∈ q'.constraints, kv'.1 ∉ s := by
          intro T'
          induction T' with
          | leaf o' =>
            intro s q' _ hq' kv' hkv'
            rw [DTree.paths_leaf, List.mem_singleton] at hq'; subst hq'; simp at hkv'
          | node j k' ih' =>
            intro s q' hro' hq' kv' hkv'
            rw [DTree.readOnce_node] at hro'; rw [DTree.paths_node, List.mem_flatMap] at hq'
            rcases hq' with ⟨a, _, hq''⟩; rw [List.mem_map] at hq''
            rcases hq'' with ⟨r, hr, rfl⟩
            rcases List.mem_cons.mp hkv' with rfl | hkv''
            · exact hro'.1
            · exact fun hmem ↦ ih' a (hro'.2 a) hr kv' hkv'' (Finset.mem_insert_of_mem hmem)
        exact hmem_seen (hro.2 b) hq kv hkv (heq ▸ Finset.mem_insert_self i seen)
      rw [Function.update_of_ne hne]; exact hqx kv hkv
    · have hne : j ≠ i := fun heq ↦ hro.1 (heq ▸ hj)
      rw [Function.update_of_ne hne]; exact hxs j (Finset.mem_insert_of_mem hj)

end TreePrimitives

/-! ### 2. False-Clause Decision-Tree CNF Refutations -/

section CNFRefutations

variable {n : ℕ}

/-- A Boolean decision tree `T` whose leaves carry clauses is a false-clause CNF refutation of
`φ : CNF n` if, on every total Boolean assignment `σ`, the returned clause `T.eval σ` belongs to
`φ` and evaluates to `false` under `σ`. -/
def IsDTreeCNFRefutation (φ : CNF n) (T : DTree (Fin n) Bool (Clause n)) : Prop :=
  ∀ σ : Fin n → Bool, T.eval σ ∈ φ ∧ evalClause (T.eval σ) σ = false

/-- Definitional unfolding of `IsDTreeCNFRefutation`. -/
theorem isDTreeCNFRefutation_def (φ : CNF n) (T : DTree (Fin n) Bool (Clause n)) :
    IsDTreeCNFRefutation φ T =
      ∀ σ : Fin n → Bool, T.eval σ ∈ φ ∧ evalClause (T.eval σ) σ = false := by rfl

/-- Logical equivalence for `IsDTreeCNFRefutation`. -/
@[simp, grind =] theorem isDTreeCNFRefutation_iff {φ : CNF n}
    {T : DTree (Fin n) Bool (Clause n)} :
    IsDTreeCNFRefutation φ T ↔
      ∀ σ : Fin n → Bool, T.eval σ ∈ φ ∧ evalClause (T.eval σ) σ = false := by exact Iff.rfl

/-- False-clause decision-tree refutations are monotone under adding clauses to the CNF. -/
theorem IsDTreeCNFRefutation.mono {φ₁ φ₂ : CNF n} {T : DTree (Fin n) Bool (Clause n)}
    (hsub : φ₁ ⊆ φ₂) (hT : IsDTreeCNFRefutation φ₁ T) :
    IsDTreeCNFRefutation φ₂ T :=
  fun σ ↦ ⟨hsub (hT σ).1, (hT σ).2⟩

/-- A single-leaf tree labeled by the empty clause refutes `φ` iff `∅ ∈ φ`. -/
theorem isDTreeCNFRefutation_leaf_empty_iff {φ : CNF n} :
    IsDTreeCNFRefutation φ (.leaf ∅) ↔ (∅ : Clause n) ∈ φ := by
  constructor
  · intro h
    exact (h (fun _ ↦ false)).1
  · intro h σ
    exact ⟨h, by simp [evalClause_empty]⟩

/-- Conditional false-clause refutation of `φ` on all assignments satisfying a conjunction of
literals `ρ`. -/
def IsDTreeCNFRefutationUnder (φ : CNF n) (ρ : Finset (Literal n))
    (T : DTree (Fin n) Bool (Clause n)) : Prop :=
  ∀ σ : Fin n → Bool, Term.eval ρ σ = true → T.eval σ ∈ φ ∧ evalClause (T.eval σ) σ = false

/-- Definitional unfolding of `IsDTreeCNFRefutationUnder`. -/
theorem isDTreeCNFRefutationUnder_def (φ : CNF n) (ρ : Finset (Literal n))
    (T : DTree (Fin n) Bool (Clause n)) :
    IsDTreeCNFRefutationUnder φ ρ T =
      ∀ σ : Fin n → Bool, Term.eval ρ σ = true →
        T.eval σ ∈ φ ∧ evalClause (T.eval σ) σ = false := by rfl

/-- Logical equivalence for `IsDTreeCNFRefutationUnder`. -/
@[simp, grind =] theorem isDTreeCNFRefutationUnder_iff {φ : CNF n} {ρ : Finset (Literal n)}
    {T : DTree (Fin n) Bool (Clause n)} :
    IsDTreeCNFRefutationUnder φ ρ T ↔
      ∀ σ : Fin n → Bool, Term.eval ρ σ = true →
        T.eval σ ∈ φ ∧ evalClause (T.eval σ) σ = false := by exact Iff.rfl

/-- Under the empty partial assignment, `IsDTreeCNFRefutationUnder` coincides with
`IsDTreeCNFRefutation`. -/
theorem isDTreeCNFRefutationUnder_empty_iff {φ : CNF n}
    {T : DTree (Fin n) Bool (Clause n)} :
    IsDTreeCNFRefutationUnder φ ∅ T ↔ IsDTreeCNFRefutation φ T := by
  simp [isDTreeCNFRefutationUnder_iff, isDTreeCNFRefutation_iff, Term.eval_empty]

/-- Structural branching characterization of `IsDTreeCNFRefutationUnder` at an internal node. -/
theorem isDTreeCNFRefutationUnder_node_iff {φ : CNF n} {ρ : Finset (Literal n)}
    {v : Fin n} {k : Bool → DTree (Fin n) Bool (Clause n)} :
    IsDTreeCNFRefutationUnder φ ρ (.node v k) ↔
      IsDTreeCNFRefutationUnder φ (insert ⟨v, false⟩ ρ) (k false) ∧
      IsDTreeCNFRefutationUnder φ (insert ⟨v, true⟩ ρ) (k true) := by
  refine ⟨fun h ↦ ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩, fun ⟨hf, ht⟩ σ hσ ↦ ?_⟩
  · rw [Term.eval_insert, Bool.and_eq_true, Literal.eval_eq_true_iff] at hσ
    simpa [DTree.eval_node, hσ.1] using h σ hσ.2
  · rw [Term.eval_insert, Bool.and_eq_true, Literal.eval_eq_true_iff] at hσ
    simpa [DTree.eval_node, hσ.1] using h σ hσ.2
  · cases hv : σ v <;> rw [DTree.eval_node, hv]
    · exact hf σ (by simp [Term.eval_insert, hv, hσ])
    · exact ht σ (by simp [Term.eval_insert, hv, hσ])

/-- Path-level characterization of false-clause decision-tree refutations via `DTree.paths`. -/
def IsPathClauseRefutation (φ : CNF n) (T : DTree (Fin n) Bool (Clause n)) : Prop :=
  ∀ p ∈ T.paths [false, true], ∀ σ : Fin n → Bool, p.Matches σ →
    p.label ∈ φ ∧ evalClause p.label σ = false

/-- Definitional unfolding of `IsPathClauseRefutation`. -/
theorem isPathClauseRefutation_def (φ : CNF n) (T : DTree (Fin n) Bool (Clause n)) :
    IsPathClauseRefutation φ T =
      ∀ p ∈ T.paths [false, true], ∀ σ : Fin n → Bool, p.Matches σ →
        p.label ∈ φ ∧ evalClause p.label σ = false := by rfl

/-- Logical equivalence for `IsPathClauseRefutation`. -/
@[simp, grind =] theorem isPathClauseRefutation_iff {φ : CNF n}
    {T : DTree (Fin n) Bool (Clause n)} :
    IsPathClauseRefutation φ T ↔
      ∀ p ∈ T.paths [false, true], ∀ σ : Fin n → Bool, p.Matches σ →
        p.label ∈ φ ∧ evalClause p.label σ = false := by exact Iff.rfl

/-- A decision tree is a false-clause refutation of `φ` iff every root-to-leaf path in
`T.paths [false, true]` labels every matching assignment with a falsified clause of `φ`. -/
theorem isDTreeCNFRefutation_iff_paths {φ : CNF n} {T : DTree (Fin n) Bool (Clause n)} :
    IsDTreeCNFRefutation φ T ↔ IsPathClauseRefutation φ T := by
  constructor
  · intro hT p hp σ hm
    have heval := DTree.eval_eq_label_of_mem_paths [false, true] hp hm
    simpa [heval] using hT σ
  · intro hp σ
    have hnd : ([false, true] : List Bool).Nodup := by decide
    have hmem : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by
      intro b; cases b <;> simp
    obtain ⟨p, ⟨hp_in, hp_match⟩, _⟩ :=
      DTree.existsUnique_mem_paths_matches hnd hmem T σ
    have heval := DTree.eval_eq_label_of_mem_paths [false, true] hp_in hp_match
    simpa [heval] using hp p hp_in σ hp_match

/-- In a read-once false-clause refutation of `φ`, every leaf path label belongs to `φ`. -/
theorem path_label_mem_of_readOnce_refutation {φ : CNF n} {T : DTree (Fin n) Bool (Clause n)}
    (hT : IsDTreeCNFRefutation φ T) (hro : T.IsReadOnce)
    {p : DTree.Path (Fin n) Bool (Clause n)} (hp : p ∈ T.paths [false, true]) :
    p.label ∈ φ := by
  rw [DTree.isReadOnce_def] at hro
  obtain ⟨σ, hmatch, _⟩ := exists_matches_of_mem_paths_of_readOnce hro hp
  exact ((isDTreeCNFRefutation_iff_paths.mp hT) p hp σ hmatch).1

/-- Soundness of decision-tree search refutations: any decision tree returning a falsified clause
of `φ` on every total assignment certifies that `φ` is unsatisfiable. -/
theorem dtree_leafFalsifiedClause_certifies_unsatCNF {φ : CNF n}
    {T : DTree (Fin n) Bool (Clause n)} (hT : IsDTreeCNFRefutation φ T) :
    φ.IsUnsatisfiable := by
  rw [CNF.isUnsatisfiable_iff, CNF.isSatisfiable_iff]
  rintro ⟨σ, hsat⟩
  obtain ⟨hmem, hfalse⟩ := hT σ
  have htrue : evalClause (T.eval σ) σ = true := (CNF.satisfies_iff.mp hsat) _ hmem
  rw [htrue] at hfalse
  cases hfalse

/-- Pruning any decision-tree refutation of `φ` yields a read-once refutation of `φ` with no more
leaves, edges, or depth. -/
theorem isDTreeCNFRefutation_pruneDTree_empty {φ : CNF n}
    {T : DTree (Fin n) Bool (Clause n)} (hT : IsDTreeCNFRefutation φ T) :
    IsDTreeCNFRefutation φ (pruneDTree (fun _ ↦ none) T) := by
  intro σ
  simpa [eval_pruneDTree_empty] using hT σ

/-- Completeness of read-once decision-tree CNF refutations: every unsatisfiable `φ : CNF n`
admits a read-once false-clause decision-tree refutation of depth at most `n` and with
`T.numLeaves ≤ T.numEdges + 1`. -/
theorem exists_readOnce_dtreeRefutation_of_unsat {φ : CNF n} (hunsat : φ.IsUnsatisfiable) :
    ∃ T : DTree (Fin n) Bool (Clause n),
      IsDTreeCNFRefutation φ T ∧ T.IsReadOnce ∧ T.depth ≤ n ∧ T.numLeaves ≤ T.numEdges + 1 := by
  have hpick : ∀ σ : Fin n → Bool, ∃ C ∈ φ, evalClause C σ = false := by
    intro σ
    have hnsat : ¬ φ.Satisfies σ := fun hsat ↦
      (CNF.isUnsatisfiable_iff.mp hunsat) ⟨σ, hsat⟩
    rw [CNF.satisfies_iff] at hnsat
    push Not at hnsat
    rcases hnsat with ⟨C, hC, hne⟩
    exact ⟨C, hC, Bool.eq_false_iff.mpr hne⟩
  let f : (Fin n → Bool) → Clause n := fun σ ↦ Classical.choose (hpick σ)
  let T : DTree (Fin n) Bool (Clause n) := compileListTree f (List.finRange n) (fun _ ↦ false)
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  refine ⟨T, ?_, isReadOnce_compileListTree f _ hnd _, ?_,
    DTree.numLeaves_le_numEdges_add_one T⟩
  · intro σ
    have heval : T.eval σ = f σ := by
      rw [eval_compileListTree f _ hnd]
      congr 1
      funext j
      simp [List.mem_finRange]
    rw [heval]
    exact Classical.choose_spec (hpick σ)
  · rw [depth_compileListTree, List.length_finRange]

/-- Soundness and completeness: a CNF `φ` is unsatisfiable iff it admits a false-clause
decision-tree refutation. -/
theorem isUnsatisfiable_iff_exists_dtreeRefutation {φ : CNF n} :
    φ.IsUnsatisfiable ↔ ∃ T : DTree (Fin n) Bool (Clause n), IsDTreeCNFRefutation φ T := by
  constructor
  · intro h
    obtain ⟨T, hT, _, _, _⟩ := exists_readOnce_dtreeRefutation_of_unsat h
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    exact dtree_leafFalsifiedClause_certifies_unsatCNF hT

/-- Soundness and completeness for read-once refutations: `φ` is unsatisfiable iff it admits a
read-once false-clause decision-tree refutation. -/
theorem isUnsatisfiable_iff_exists_readOnce_dtreeRefutation {φ : CNF n} :
    φ.IsUnsatisfiable ↔
      ∃ T : DTree (Fin n) Bool (Clause n), IsDTreeCNFRefutation φ T ∧ T.IsReadOnce := by
  constructor
  · intro h
    obtain ⟨T, hT, hro, _, _⟩ := exists_readOnce_dtreeRefutation_of_unsat h
    exact ⟨T, hT, hro⟩
  · rintro ⟨T, hT, _⟩
    exact dtree_leafFalsifiedClause_certifies_unsatCNF hT

/-- Every read-once decision tree on `Fin n` has depth at most `n`, leaf count at most `2 ^ n`,
and leaf count at most `T.numEdges + 1`. -/
theorem readOnce_dtreeRefutation_sizeBounds {T : DTree (Fin n) Bool (Clause n)}
    (hro : T.IsReadOnce) :
    T.depth ≤ n ∧ T.numLeaves ≤ 2 ^ n ∧ T.numLeaves ≤ T.numEdges + 1 := by
  have hd : T.depth ≤ n := by
    simpa using DTree.depth_le_card_of_readOnce hro
  exact ⟨hd, (numLeaves_le_two_pow_depth T).trans (Nat.pow_le_pow_right (by omega) hd),
    DTree.numLeaves_le_numEdges_add_one T⟩

end CNFRefutations

/-! ### 3. Quantifier-Prefix Duality and De Morgan Game Semantics -/

section QuantifierDuality

/-- Dualizes every block quantifier of a `QuantifierPrefix n` via
`PaperLib.ProofComplexity.Quantifier.dual`, preserving block structure, alternation, and
variable-to-block assignment. -/
@[expose] def dualQuantifierPrefix {n : ℕ} (Q : QuantifierPrefix n) : QuantifierPrefix n where
  numBlocks := Q.numBlocks
  blockQuant := fun b ↦ (Q.blockQuant b).dual
  alternating := by
    intro i hi hEq
    apply Q.alternating i hi
    have := congrArg Quantifier.dual hEq
    simpa [Quantifier.dual_dual] using this
  blockOf := Q.blockOf
  block_nonempty := Q.block_nonempty

/-- `dualQuantifierPrefix` preserves `numBlocks`. -/
@[simp, grind =] theorem dualQuantifierPrefix_numBlocks {n : ℕ} (Q : QuantifierPrefix n) :
    (dualQuantifierPrefix Q).numBlocks = Q.numBlocks := rfl

/-- `dualQuantifierPrefix` dualizes `blockQuant` pointwise. -/
@[simp, grind =] theorem dualQuantifierPrefix_blockQuant {n : ℕ} (Q : QuantifierPrefix n)
    (b : Fin Q.numBlocks) :
    (dualQuantifierPrefix Q).blockQuant b = (Q.blockQuant b).dual := rfl

/-- `dualQuantifierPrefix` preserves `blockOf`. -/
@[simp, grind =] theorem dualQuantifierPrefix_blockOf {n : ℕ} (Q : QuantifierPrefix n)
    (v : Fin n) :
    (dualQuantifierPrefix Q).blockOf v = Q.blockOf v := rfl

/-- `dualQuantifierPrefix` dualizes per-variable quantifiers. -/
@[simp, grind =] theorem dualQuantifierPrefix_quant {n : ℕ} (Q : QuantifierPrefix n)
    (v : Fin n) :
    (dualQuantifierPrefix Q).quant v = (Q.quant v).dual := rfl

/-- `dualQuantifierPrefix` is involutive. -/
@[simp, grind =] theorem dualQuantifierPrefix_dual {n : ℕ} (Q : QuantifierPrefix n) :
    dualQuantifierPrefix (dualQuantifierPrefix Q) = Q := by
  cases Q with
  | mk nb bq alt bo bne =>
    simp [dualQuantifierPrefix, Quantifier.dual_dual]

/-- The purely universal quantifier prefix on `n` Boolean variables, defined as the dual of
`QuantifierPrefix.allExistential n`. -/
@[expose] def allUniversal (n : ℕ) : QuantifierPrefix n :=
  dualQuantifierPrefix (QuantifierPrefix.allExistential n)

/-- Definitional unfolding of `allUniversal`. -/
theorem allUniversal_def (n : ℕ) :
    allUniversal n = dualQuantifierPrefix (QuantifierPrefix.allExistential n) := rfl

/-- Every variable in `allUniversal n` is universally quantified. -/
theorem allUniversal_quant {n : ℕ} (v : Fin n) :
    (allUniversal n).quant v = .forall := by
  rw [allUniversal_def, dualQuantifierPrefix_quant, QuantifierPrefix.allExistential_quant,
    Quantifier.dual_exists]

/-- Every block of `allUniversal n` is universally quantified. -/
@[simp, grind =] theorem allUniversal_blockQuant {n : ℕ} (b : Fin (allUniversal n).numBlocks) :
    (allUniversal n).blockQuant b = .forall := by
  obtain ⟨v, hv⟩ := (allUniversal n).block_nonempty b
  rw [← hv, ← QuantifierPrefix.quant_apply]
  exact allUniversal_quant v

/-- Dualizing `allUniversal n` recovers `QuantifierPrefix.allExistential n`. -/
@[simp, grind =] theorem dualQuantifierPrefix_allUniversal (n : ℕ) :
    dualQuantifierPrefix (allUniversal n) = QuantifierPrefix.allExistential n :=
  dualQuantifierPrefix_dual _

/-- Purely universal prenex `QCNF` obtained from a propositional `CNF n` by discarding
tautological clauses and quantifying all variables universally. -/
@[expose] def ofAllForallCNF (n : ℕ) (φ : CNF n) : QCNF where
  numVars := n
  qprefix := allUniversal n
  matrix := φ.filter (fun C ↦ ¬ C.IsTautological)
  nonTautological := fun _ hC ↦ (Finset.mem_filter.mp hC).2

/-- Definitional unfolding of `ofAllForallCNF`. -/
theorem ofAllForallCNF_def (n : ℕ) (φ : CNF n) :
    ofAllForallCNF n φ =
      { numVars := n
        qprefix := allUniversal n
        matrix := φ.filter (fun C ↦ ¬ C.IsTautological)
        nonTautological := fun _ hC ↦ (Finset.mem_filter.mp hC).2 } := rfl

/-- The variable count of `ofAllForallCNF n φ` is `n`. -/
@[simp, grind =] theorem ofAllForallCNF_numVars (n : ℕ) (φ : CNF n) :
    (ofAllForallCNF n φ).numVars = n := rfl

/-- The quantifier prefix of `ofAllForallCNF n φ` is `allUniversal n`. -/
@[simp, grind =] theorem ofAllForallCNF_qprefix (n : ℕ) (φ : CNF n) :
    (ofAllForallCNF n φ).qprefix = allUniversal n := rfl

/-- Filtering out tautological clauses preserves CNF satisfaction on every assignment. -/
theorem satisfies_filter_not_isTautological_iff {n : ℕ} (φ : CNF n) (σ : Fin n → Bool) :
    CNF.Satisfies (φ.filter (fun C ↦ ¬ C.IsTautological)) σ ↔ φ.Satisfies σ := by
  rw [CNF.satisfies_iff, CNF.satisfies_iff]
  constructor
  · intro h C hC
    by_cases htaut : C.IsTautological
    · exact evalClause_eq_true_of_hasContradictoryPair htaut σ
    · exact h C (Finset.mem_filter.mpr ⟨hC, htaut⟩)
  · intro h C hC
    exact h C (Finset.mem_filter.mp hC).1

/-- Generalized quantifier-prefix evaluation of an arbitrary Boolean predicate `P` starting from
block index `b`. -/
noncomputable def evalPrefixFrom {n : ℕ} (Q : QuantifierPrefix n)
    (P : (Fin n → Bool) → Prop) (σ : Fin n → Bool) (b : ℕ) : Prop :=
  if hb : b < Q.numBlocks then
    match Q.blockQuant ⟨b, hb⟩ with
    | .exists => ∃ τ : Fin n → Bool,
        evalPrefixFrom Q P (fun v ↦ if (Q.blockOf v).1 = b then τ v else σ v) (b + 1)
    | .forall => ∀ τ : Fin n → Bool,
        evalPrefixFrom Q P (fun v ↦ if (Q.blockOf v).1 = b then τ v else σ v) (b + 1)
  else
    P σ
termination_by Q.numBlocks - b
decreasing_by
  all_goals omega

/-- Definitional unfolding of `evalPrefixFrom`. -/
theorem evalPrefixFrom_def {n : ℕ} (Q : QuantifierPrefix n) (P : (Fin n → Bool) → Prop)
    (σ : Fin n → Bool) (b : ℕ) :
    evalPrefixFrom Q P σ b =
      (if hb : b < Q.numBlocks then
        match Q.blockQuant ⟨b, hb⟩ with
        | .exists => ∃ τ : Fin n → Bool,
            evalPrefixFrom Q P (fun v ↦ if (Q.blockOf v).1 = b then τ v else σ v) (b + 1)
        | .forall => ∀ τ : Fin n → Bool,
            evalPrefixFrom Q P (fun v ↦ if (Q.blockOf v).1 = b then τ v else σ v) (b + 1)
      else
        P σ) := by
  rw [evalPrefixFrom]
  split_ifs with hb
  · cases Q.blockQuant ⟨b, hb⟩ <;> rfl
  · rfl

/-- Base case: at or past `Q.numBlocks`, `evalPrefixFrom` reduces to `P σ`. -/
@[simp, grind =] theorem evalPrefixFrom_ge {n : ℕ} (Q : QuantifierPrefix n)
    (P : (Fin n → Bool) → Prop) (σ : Fin n → Bool) {b : ℕ} (hb : Q.numBlocks ≤ b) :
    evalPrefixFrom Q P σ b ↔ P σ := by
  rw [evalPrefixFrom_def]
  split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr hb)
  · exact Iff.rfl

/-- Step case of `evalPrefixFrom` at an existential block. -/
theorem evalPrefixFrom_exists {n : ℕ} (Q : QuantifierPrefix n) (P : (Fin n → Bool) → Prop)
    (σ : Fin n → Bool) {b : ℕ} (hb : b < Q.numBlocks) (hq : Q.blockQuant ⟨b, hb⟩ = .exists) :
    evalPrefixFrom Q P σ b ↔ ∃ τ : Fin n → Bool,
      evalPrefixFrom Q P (fun v ↦ if (Q.blockOf v).1 = b then τ v else σ v) (b + 1) := by
  rw [evalPrefixFrom_def]; split_ifs; rw [hq]

/-- Step case of `evalPrefixFrom` at a universal block. -/
theorem evalPrefixFrom_forall {n : ℕ} (Q : QuantifierPrefix n) (P : (Fin n → Bool) → Prop)
    (σ : Fin n → Bool) {b : ℕ} (hb : b < Q.numBlocks) (hq : Q.blockQuant ⟨b, hb⟩ = .forall) :
    evalPrefixFrom Q P σ b ↔ ∀ τ : Fin n → Bool,
      evalPrefixFrom Q P (fun v ↦ if (Q.blockOf v).1 = b then τ v else σ v) (b + 1) := by
  rw [evalPrefixFrom_def]; split_ifs; rw [hq]

/-- Monotonicity of `evalPrefixFrom` in the terminal predicate `P`. -/
theorem evalPrefixFrom_mono {n : ℕ} (Q : QuantifierPrefix n) {P₁ P₂ : (Fin n → Bool) → Prop}
    (hP : ∀ τ, P₁ τ → P₂ τ) (σ : Fin n → Bool) (b : ℕ) :
    evalPrefixFrom Q P₁ σ b → evalPrefixFrom Q P₂ σ b := by
  have key : ∀ k (b : ℕ), k = Q.numBlocks - b → ∀ σ : Fin n → Bool,
      evalPrefixFrom Q P₁ σ b → evalPrefixFrom Q P₂ σ b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk σ h1
      by_cases hb : b < Q.numBlocks
      · cases hq : Q.blockQuant ⟨b, hb⟩
        · rw [evalPrefixFrom_exists Q P₁ σ hb hq] at h1
          rw [evalPrefixFrom_exists Q P₂ σ hb hq]
          rcases h1 with ⟨τ, hτ⟩
          exact ⟨τ, ih (Q.numBlocks - (b + 1)) (by omega) (b + 1) rfl _ hτ⟩
        · rw [evalPrefixFrom_forall Q P₁ σ hb hq] at h1
          rw [evalPrefixFrom_forall Q P₂ σ hb hq]
          intro τ
          exact ih (Q.numBlocks - (b + 1)) (by omega) (b + 1) rfl _ (h1 τ)
      · have hge : Q.numBlocks ≤ b := Nat.not_lt.mp hb
        rw [evalPrefixFrom_ge Q P₁ σ hge] at h1
        rw [evalPrefixFrom_ge Q P₂ σ hge]
        exact hP σ h1
  exact key (Q.numBlocks - b) b rfl σ

/-- Pointwise equivalence of terminal predicates yields equivalence of `evalPrefixFrom`. -/
theorem evalPrefixFrom_congr_pred {n : ℕ} (Q : QuantifierPrefix n)
    {P₁ P₂ : (Fin n → Bool) → Prop} (hP : ∀ τ, P₁ τ ↔ P₂ τ) (σ : Fin n → Bool) (b : ℕ) :
    evalPrefixFrom Q P₁ σ b ↔ evalPrefixFrom Q P₂ σ b :=
  ⟨evalPrefixFrom_mono Q (fun τ h ↦ (hP τ).mp h) σ b,
    evalPrefixFrom_mono Q (fun τ h ↦ (hP τ).mpr h) σ b⟩

/-- `QCNF.evalFrom` agrees with `evalPrefixFrom` applied to matrix satisfaction. -/
theorem qcnf_evalFrom_iff_evalPrefixFrom (Φ : QCNF) (σ : Fin Φ.numVars → Bool) (b : ℕ) :
    Φ.evalFrom σ b ↔ evalPrefixFrom Φ.qprefix Φ.matrix.Satisfies σ b := by
  have key : ∀ k (b : ℕ), k = Φ.qprefix.numBlocks - b → ∀ σ : Fin Φ.numVars → Bool,
      Φ.evalFrom σ b ↔ evalPrefixFrom Φ.qprefix Φ.matrix.Satisfies σ b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk σ
      by_cases hb : b < Φ.qprefix.numBlocks
      · cases hq : Φ.qprefix.blockQuant ⟨b, hb⟩
        · rw [QCNF.evalFrom_exists Φ σ hb hq, evalPrefixFrom_exists Φ.qprefix _ σ hb hq]
          exact exists_congr fun τ ↦ ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl _
        · rw [QCNF.evalFrom_forall Φ σ hb hq, evalPrefixFrom_forall Φ.qprefix _ σ hb hq]
          exact forall_congr' fun τ ↦ ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl _
      · have hge : Φ.qprefix.numBlocks ≤ b := Nat.not_lt.mp hb
        rw [QCNF.evalFrom_ge Φ σ hge, evalPrefixFrom_ge Φ.qprefix _ σ hge]
  exact key (Φ.qprefix.numBlocks - b) b rfl σ

/-- Exact De Morgan duality for `evalPrefixFrom`: negating a quantified evaluation dualizes every
block quantifier and negates the terminal predicate. -/
theorem not_evalPrefixFrom_iff {n : ℕ} (Q : QuantifierPrefix n) (P : (Fin n → Bool) → Prop)
    (σ : Fin n → Bool) (b : ℕ) :
    (¬ evalPrefixFrom Q P σ b) ↔ evalPrefixFrom (dualQuantifierPrefix Q) (fun τ ↦ ¬ P τ) σ b := by
  have key : ∀ k (b : ℕ), k = Q.numBlocks - b → ∀ σ : Fin n → Bool,
      (¬ evalPrefixFrom Q P σ b) ↔
        evalPrefixFrom (dualQuantifierPrefix Q) (fun τ ↦ ¬ P τ) σ b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk σ
      by_cases hb : b < Q.numBlocks
      · have hb' : b < (dualQuantifierPrefix Q).numBlocks := hb
        cases hq : Q.blockQuant ⟨b, hb⟩
        · have hq' : (dualQuantifierPrefix Q).blockQuant ⟨b, hb'⟩ = .forall := by
            simp [dualQuantifierPrefix, hq]
          rw [evalPrefixFrom_exists Q P σ hb hq,
            evalPrefixFrom_forall (dualQuantifierPrefix Q) _ σ hb' hq', not_exists]
          exact forall_congr' fun τ ↦ ih (Q.numBlocks - (b + 1)) (by omega) (b + 1) rfl _
        · have hq' : (dualQuantifierPrefix Q).blockQuant ⟨b, hb'⟩ = .exists := by
            simp [dualQuantifierPrefix, hq]
          rw [evalPrefixFrom_forall Q P σ hb hq,
            evalPrefixFrom_exists (dualQuantifierPrefix Q) _ σ hb' hq', not_forall]
          exact exists_congr fun τ ↦ ih (Q.numBlocks - (b + 1)) (by omega) (b + 1) rfl _
      · have hge : Q.numBlocks ≤ b := Nat.not_lt.mp hb
        rw [evalPrefixFrom_ge Q P σ hge,
          evalPrefixFrom_ge (dualQuantifierPrefix Q) (fun τ ↦ ¬ P τ) σ hge]
  exact key (Q.numBlocks - b) b rfl σ

/-- De Morgan quantifier-prefix duality for `PaperLib.ProofComplexity.QCNF.evalFrom`: negating
`Φ.evalFrom σ b` dualizes `Φ.qprefix` via `PaperLib.ProofComplexity.Quantifier.dual` and negates
matrix satisfaction. -/
@[simp] theorem qcnf_evalFrom_deMorgan_quantifierDual_simp (Φ : QCNF)
    (σ : Fin Φ.numVars → Bool) (b : ℕ) :
    (¬ Φ.evalFrom σ b) ↔
      evalPrefixFrom (dualQuantifierPrefix Φ.qprefix) (fun τ ↦ ¬ Φ.matrix.Satisfies τ) σ b := by
  rw [qcnf_evalFrom_iff_evalPrefixFrom, not_evalPrefixFrom_iff]

/-- If two `QCNF` formulas share variable count `n`, have dual quantifier prefixes, and have
complementary matrix satisfaction predicates, then their `evalFrom` evaluations are exact logical
negations at every block `b`. -/
theorem qcnf_evalFrom_dual_iff {Φ Ψ : QCNF} (hn : Ψ.numVars = Φ.numVars)
    (hpref : Ψ.qprefix = hn ▸ dualQuantifierPrefix Φ.qprefix)
    (hmat : ∀ σ : Fin Φ.numVars → Bool,
      Ψ.matrix.Satisfies (fun v ↦ σ (Fin.cast hn v)) ↔ ¬ Φ.matrix.Satisfies σ)
    (σ : Fin Φ.numVars → Bool) (b : ℕ) :
    Ψ.evalFrom (fun v ↦ σ (Fin.cast hn v)) b ↔ ¬ Φ.evalFrom σ b := by
  cases Φ with
  | mk n₁ Q₁ M₁ nt₁ =>
    cases Ψ with
    | mk n₂ Q₂ M₂ nt₂ =>
      dsimp only at hn hpref hmat σ
      subst hn
      dsimp only at hpref hmat
      subst hpref
      rw [qcnf_evalFrom_iff_evalPrefixFrom, qcnf_evalFrom_deMorgan_quantifierDual_simp]
      exact evalPrefixFrom_congr_pred (dualQuantifierPrefix Q₁) hmat σ b

/-- Purely universal `QCNF` truth characterization: if every variable of `Φ` is universally
quantified, then `Φ.IsTrue` holds iff every total Boolean assignment satisfies `Φ.matrix`. -/
theorem qcnf_isTrue_iff_forall_satisfies_of_allForall (Φ : QCNF)
    (hforall : ∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .forall) :
    Φ.IsTrue ↔ ∀ σ : Fin Φ.numVars → Bool, Φ.matrix.Satisfies σ := by
  rw [QCNF.isTrue_def]
  by_cases hnb : Φ.qprefix.numBlocks = 0
  · rw [QCNF.evalFrom_ge Φ _ (by omega)]
    exact ⟨fun h σ ↦ (by
      have heq : σ = fun _ ↦ false :=
        funext fun v ↦ Fin.elim0 (hnb ▸ Φ.qprefix.blockOf v)
      rwa [heq]), fun h ↦ h _⟩
  · have hpos : 0 < Φ.qprefix.numBlocks := Nat.pos_of_ne_zero hnb
    have hallb : ∀ b : Fin Φ.qprefix.numBlocks, Φ.qprefix.blockQuant b = .forall := fun b ↦ by
      obtain ⟨v, hv⟩ := Φ.qprefix.block_nonempty b
      have hqv := hforall v
      rwa [QuantifierPrefix.quant_apply, hv] at hqv
    have hnb1 : Φ.qprefix.numBlocks = 1 := by
      by_contra hne
      have h2 : 1 < Φ.qprefix.numBlocks := by omega
      have halt := Φ.qprefix.alternating 0 h2
      rw [hallb ⟨0, hpos⟩, hallb ⟨1, h2⟩] at halt
      exact halt rfl
    rw [QCNF.evalFrom_forall Φ _ hpos (hallb ⟨0, hpos⟩)]
    refine forall_congr' fun τ ↦ ?_
    rw [QCNF.evalFrom_ge Φ _ (by omega)]
    have heq : (fun v ↦ if (Φ.qprefix.blockOf v).1 = 0 then τ v else false) = τ := by
      funext v; have := (Φ.qprefix.blockOf v).2; simp [show (Φ.qprefix.blockOf v).1 = 0 by omega]
    rw [heq]

/-- Purely universal `QCNF` specialization: `(ofAllForallCNF n φ).IsTrue` holds iff `φ` is a
propositional tautology (satisfied by every total Boolean assignment). -/
theorem qcnf_allForall_isTrue_iff_tautology (n : ℕ) (φ : CNF n) :
    (ofAllForallCNF n φ).IsTrue ↔ ∀ σ : Fin n → Bool, φ.Satisfies σ := by
  rw [qcnf_isTrue_iff_forall_satisfies_of_allForall (ofAllForallCNF n φ)
    (fun v ↦ allUniversal_quant v)]
  exact forall_congr' fun σ ↦ satisfies_filter_not_isTautological_iff φ σ

/-- Purely existential `QCNF` falsity characterization: if every variable of `Φ` is existentially
quantified, then `¬ Φ.IsTrue` holds iff `Φ.matrix` is unsatisfiable. -/
theorem qcnf_notIsTrue_iff_unsat_of_allExists (Φ : QCNF)
    (hexists : ∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .exists) :
    (¬ Φ.IsTrue) ↔ Φ.matrix.IsUnsatisfiable := by
  rw [QCNF.isTrue_def, qcnf_evalFrom_deMorgan_quantifierDual_simp,
    CNF.isUnsatisfiable_iff, CNF.isSatisfiable_iff, not_exists]
  by_cases hnb : Φ.qprefix.numBlocks = 0
  · rw [evalPrefixFrom_ge _ _ _ (by rw [dualQuantifierPrefix_numBlocks]; omega)]
    exact ⟨fun h σ ↦ (by
      have heq : σ = fun _ ↦ false :=
        funext fun v ↦ Fin.elim0 (hnb ▸ Φ.qprefix.blockOf v)
      rwa [heq]), fun h ↦ h _⟩
  · have hpos : 0 < Φ.qprefix.numBlocks := Nat.pos_of_ne_zero hnb
    have hallb : ∀ b : Fin Φ.qprefix.numBlocks, Φ.qprefix.blockQuant b = .exists := fun b ↦ by
      obtain ⟨v, hv⟩ := Φ.qprefix.block_nonempty b
      have hqv := hexists v
      rwa [QuantifierPrefix.quant_apply, hv] at hqv
    have hnb1 : Φ.qprefix.numBlocks = 1 := by
      by_contra hne
      have h2 : 1 < Φ.qprefix.numBlocks := by omega
      have halt := Φ.qprefix.alternating 0 h2
      rw [hallb ⟨0, hpos⟩, hallb ⟨1, h2⟩] at halt
      exact halt rfl
    have hqdual : (dualQuantifierPrefix Φ.qprefix).blockQuant ⟨0, hpos⟩ = .forall := by
      simp [dualQuantifierPrefix, hallb ⟨0, hpos⟩]
    rw [evalPrefixFrom_forall (dualQuantifierPrefix Φ.qprefix) _ _ hpos hqdual]
    refine forall_congr' fun τ ↦ ?_
    rw [evalPrefixFrom_ge _ _ _ (by rw [dualQuantifierPrefix_numBlocks]; omega)]
    have heq :
        (fun v ↦ if ((dualQuantifierPrefix Φ.qprefix).blockOf v).1 = 0 then τ v else false) =
          τ := by
      funext v; have := (Φ.qprefix.blockOf v).2
      simp [dualQuantifierPrefix, show (Φ.qprefix.blockOf v).1 = 0 by omega]
    rw [heq]

/-- Purely existential `QCNF` falsity equals CNF unsatisfiability: for every propositional
`φ : CNF n` (without any non-tautologicality side condition),
`¬ (QCNF.ofPropCNF n φ).IsTrue ↔ φ.IsUnsatisfiable`. -/
theorem qcnf_allExists_notIsTrue_iff_unsatCNF (n : ℕ) (φ : CNF n) :
    (¬ (QCNF.ofPropCNF n φ).IsTrue) ↔ φ.IsUnsatisfiable := by
  rw [qcnf_notIsTrue_iff_unsat_of_allExists (QCNF.ofPropCNF n φ)
    (fun v ↦ QuantifierPrefix.allExistential_quant v)]
  rw [CNF.isUnsatisfiable_iff, CNF.isUnsatisfiable_iff, CNF.isSatisfiable_iff,
    CNF.isSatisfiable_iff]
  exact not_congr <| exists_congr fun σ ↦ satisfies_filter_not_isTautological_iff φ σ

/-- Bridge connecting `QCNF.ofPropCNF` falsity directly to the existence of a read-once
false-clause decision-tree refutation. -/
theorem qcnf_ofPropCNF_isFalse_iff_exists_readOnce_dtreeRefutation (n : ℕ) (φ : CNF n) :
    (QCNF.ofPropCNF n φ).IsFalse ↔
      ∃ T : DTree (Fin n) Bool (Clause n), IsDTreeCNFRefutation φ T ∧ T.IsReadOnce := by
  rw [QCNF.isFalse_iff, qcnf_allExists_notIsTrue_iff_unsatCNF,
    isUnsatisfiable_iff_exists_readOnce_dtreeRefutation]

end QuantifierDuality

/-! ### 4. Read-Once Block-Respecting Decision-Tree Strategies for QBF Games -/

section StrategyTrees

/-- A Boolean decision tree `T` respects quantifier block threshold `b` under prefix `Q` if every
variable queried in `T` belongs to a block strictly earlier than `b`. -/
def DTreeRespectsBlock {n : ℕ} {O : Type*} (Q : QuantifierPrefix n) (b : ℕ) :
    DTree (Fin n) Bool O → Prop
  | .leaf _ => True
  | .node u k => (Q.blockOf u).1 < b ∧ ∀ a : Bool, DTreeRespectsBlock Q b (k a)

/-- Definitional unfolding of `DTreeRespectsBlock`. -/
theorem dtreeRespectsBlock_def {n : ℕ} {O : Type*} (Q : QuantifierPrefix n) (b : ℕ)
    (T : DTree (Fin n) Bool O) :
    DTreeRespectsBlock Q b T =
      match T with
      | .leaf _ => True
      | .node u k => (Q.blockOf u).1 < b ∧ ∀ a : Bool, DTreeRespectsBlock Q b (k a) := by
  cases T <;> rfl

/-- Every leaf tree respects every block threshold. -/
@[simp, grind =] theorem dtreeRespectsBlock_leaf {n : ℕ} {O : Type*} (Q : QuantifierPrefix n)
    (b : ℕ) (o : O) :
    DTreeRespectsBlock Q b (.leaf o : DTree (Fin n) Bool O) ↔ True := Iff.rfl

/-- Node unfolding of `DTreeRespectsBlock`. -/
@[simp, grind =] theorem dtreeRespectsBlock_node {n : ℕ} {O : Type*} (Q : QuantifierPrefix n)
    (b : ℕ) (u : Fin n) (k : Bool → DTree (Fin n) Bool O) :
    DTreeRespectsBlock Q b (.node u k) ↔
      (Q.blockOf u).1 < b ∧ ∀ a : Bool, DTreeRespectsBlock Q b (k a) := Iff.rfl

/-- Monotonicity of `DTreeRespectsBlock` in the block threshold `b`. -/
theorem DTreeRespectsBlock.mono {n : ℕ} {O : Type*} {Q : QuantifierPrefix n} {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) {T : DTree (Fin n) Bool O} (hT : DTreeRespectsBlock Q b₁ T) :
    DTreeRespectsBlock Q b₂ T := by
  induction T with
  | leaf o => trivial
  | node u k ih =>
    rw [dtreeRespectsBlock_node] at hT ⊢
    exact ⟨lt_of_lt_of_le hT.1 hb, fun a ↦ ih a (hT.2 a)⟩

/-- A decision tree respecting block threshold `b` depends only on variables strictly before `b`. -/
theorem dtree_eval_congr_of_respectsBlock {n : ℕ} {O : Type*} {Q : QuantifierPrefix n} {b : ℕ}
    {T : DTree (Fin n) Bool O} (hT : DTreeRespectsBlock Q b T) {σ₁ σ₂ : Fin n → Bool}
    (hσ : ∀ u : Fin n, (Q.blockOf u).1 < b → σ₁ u = σ₂ u) :
    T.eval σ₁ = T.eval σ₂ := by
  induction T with
  | leaf o => simp
  | node u k ih =>
    rw [dtreeRespectsBlock_node] at hT
    rw [DTree.eval_node, DTree.eval_node, hσ u hT.1]
    exact ih (σ₂ u) (hT.2 (σ₂ u))

/-- `compileListTree` respects block threshold `b` when every variable in `vs` lies before `b`. -/
theorem dtreeRespectsBlock_compileListTree {n : ℕ} {O : Type*} (Q : QuantifierPrefix n) (b : ℕ)
    (f : (Fin n → Bool) → O) (vs : List (Fin n))
    (hvs : ∀ u ∈ vs, (Q.blockOf u).1 < b) (acc : Fin n → Bool) :
    DTreeRespectsBlock Q b (compileListTree f vs acc) := by
  induction vs generalizing acc with
  | nil => simp
  | cons u rest ih =>
    rw [compileListTree_cons, dtreeRespectsBlock_node]
    exact ⟨hvs u List.mem_cons_self,
      fun a ↦ ih (fun w hw ↦ hvs w (List.mem_cons_of_mem u hw)) _⟩

/-- A read-once tree respecting block threshold `b` has depth bounded by the number of variables
in blocks strictly before `b`. -/
theorem depth_le_card_earlier_of_readOnce_respectsBlock {n : ℕ} {O : Type*}
    {Q : QuantifierPrefix n} {b : ℕ} {T : DTree (Fin n) Bool O}
    (hro : T.IsReadOnce) (hblk : DTreeRespectsBlock Q b T) :
    T.depth ≤ (Finset.univ.filter fun u : Fin n ↦ (Q.blockOf u).1 < b).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ (Q.blockOf u).1 < b
  have aux : ∀ (T : DTree (Fin n) Bool O) (seen : Finset (Fin n)),
      T.ReadOnce seen → DTreeRespectsBlock Q b T → T.depth ≤ (S \ seen).card := by
    intro T
    induction T with
    | leaf o => intro _ _ _; simp
    | node u k ih =>
      intro seen hro' hblk'
      rw [DTree.readOnce_node] at hro'; rw [dtreeRespectsBlock_node] at hblk'
      rw [DTree.depth_node]
      have hu : u ∈ S \ seen := by simp [S, hblk'.1, hro'.1]
      have hsub : S \ insert u seen = (S \ seen).erase u := by
        ext w; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      have hcard : (S \ insert u seen).card + 1 = (S \ seen).card :=
        hsub ▸ Finset.card_erase_add_one hu
      have hsup : (Finset.univ.sup fun a : Bool ↦ (k a).depth) ≤ (S \ insert u seen).card :=
        Finset.sup_le fun a _ ↦ ih a (insert u seen) (hro'.2 a) (hblk'.2 a)
      omega
  simpa [S] using aux T ∅ (DTree.isReadOnce_def T ▸ hro) hblk

/-- Converts a family of per-variable Boolean decision trees into a `QCNF` block strategy. -/
def dtreeBlockStrategy (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool) :
    (Fin Φ.qprefix.numBlocks) → (Fin Φ.numVars → Bool) → (Fin Φ.numVars → Bool) :=
  fun _ σ v ↦ (trees v).eval σ

/-- Definitional unfolding of `dtreeBlockStrategy`. -/
theorem dtreeBlockStrategy_def (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool) :
    dtreeBlockStrategy Φ trees = fun _ σ v ↦ (trees v).eval σ := by rfl

/-- Pointwise evaluation of `dtreeBlockStrategy`. -/
@[simp, grind =] theorem dtreeBlockStrategy_apply (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool)
    (b : Fin Φ.qprefix.numBlocks) (σ : Fin Φ.numVars → Bool) (v : Fin Φ.numVars) :
    dtreeBlockStrategy Φ trees b σ v = (trees v).eval σ := by rfl

/-- A read-once Herbrand (`∀`-player) decision-tree strategy for a `QCNF` `Φ`: every variable
tree is read-once and respects the variable's quantifier block, and every total assignment
consistent with the universal trees falsifies `Φ.matrix`. -/
def IsReadOnceForallTreeStrategy (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool) : Prop :=
  (∀ v : Fin Φ.numVars, (trees v).IsReadOnce) ∧
  (∀ v : Fin Φ.numVars, DTreeRespectsBlock Φ.qprefix (Φ.qprefix.blockOf v).1 (trees v)) ∧
  (∀ σ : Fin Φ.numVars → Bool,
    (∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .forall → σ v = (trees v).eval σ) →
    ¬ Φ.matrix.Satisfies σ)

/-- Definitional unfolding of `IsReadOnceForallTreeStrategy`. -/
theorem isReadOnceForallTreeStrategy_def (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool) :
    IsReadOnceForallTreeStrategy Φ trees =
      ((∀ v : Fin Φ.numVars, (trees v).IsReadOnce) ∧
      (∀ v : Fin Φ.numVars, DTreeRespectsBlock Φ.qprefix (Φ.qprefix.blockOf v).1 (trees v)) ∧
      (∀ σ : Fin Φ.numVars → Bool,
        (∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .forall → σ v = (trees v).eval σ) →
        ¬ Φ.matrix.Satisfies σ)) := by rfl

/-- Logical equivalence for `IsReadOnceForallTreeStrategy`. -/
@[simp, grind =] theorem isReadOnceForallTreeStrategy_iff {Φ : QCNF}
    {trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool} :
    IsReadOnceForallTreeStrategy Φ trees ↔
      ((∀ v : Fin Φ.numVars, (trees v).IsReadOnce) ∧
      (∀ v : Fin Φ.numVars, DTreeRespectsBlock Φ.qprefix (Φ.qprefix.blockOf v).1 (trees v)) ∧
      (∀ σ : Fin Φ.numVars → Bool,
        (∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .forall → σ v = (trees v).eval σ) →
        ¬ Φ.matrix.Satisfies σ)) := by exact Iff.rfl

/-- A read-once Skolem (`∃`-player) decision-tree strategy for a `QCNF` `Φ`: every variable
tree is read-once and respects the variable's quantifier block, and every total assignment
consistent with the existential trees satisfies `Φ.matrix`. -/
def IsReadOnceExistentialTreeStrategy (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool) : Prop :=
  (∀ v : Fin Φ.numVars, (trees v).IsReadOnce) ∧
  (∀ v : Fin Φ.numVars, DTreeRespectsBlock Φ.qprefix (Φ.qprefix.blockOf v).1 (trees v)) ∧
  (∀ σ : Fin Φ.numVars → Bool,
    (∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .exists → σ v = (trees v).eval σ) →
    Φ.matrix.Satisfies σ)

/-- Definitional unfolding of `IsReadOnceExistentialTreeStrategy`. -/
theorem isReadOnceExistentialTreeStrategy_def (Φ : QCNF)
    (trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool) :
    IsReadOnceExistentialTreeStrategy Φ trees =
      ((∀ v : Fin Φ.numVars, (trees v).IsReadOnce) ∧
      (∀ v : Fin Φ.numVars, DTreeRespectsBlock Φ.qprefix (Φ.qprefix.blockOf v).1 (trees v)) ∧
      (∀ σ : Fin Φ.numVars → Bool,
        (∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .exists → σ v = (trees v).eval σ) →
        Φ.matrix.Satisfies σ)) := by rfl

/-- Logical equivalence for `IsReadOnceExistentialTreeStrategy`. -/
@[simp, grind =] theorem isReadOnceExistentialTreeStrategy_iff {Φ : QCNF}
    {trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool} :
    IsReadOnceExistentialTreeStrategy Φ trees ↔
      ((∀ v : Fin Φ.numVars, (trees v).IsReadOnce) ∧
      (∀ v : Fin Φ.numVars, DTreeRespectsBlock Φ.qprefix (Φ.qprefix.blockOf v).1 (trees v)) ∧
      (∀ σ : Fin Φ.numVars → Bool,
        (∀ v : Fin Φ.numVars, Φ.qprefix.quant v = .exists → σ v = (trees v).eval σ) →
        Φ.matrix.Satisfies σ)) := by exact Iff.rfl

/-- Every read-once Herbrand decision-tree strategy yields a `ProofComplexity.IsForallStrategy`. -/
theorem isForallStrategy_of_readOnceTreeStrategy {Φ : QCNF}
    {trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool}
    (h : IsReadOnceForallTreeStrategy Φ trees) :
    IsForallStrategy Φ (dtreeBlockStrategy Φ trees) := by
  rcases h with ⟨_, hblk, hwin⟩
  refine ⟨fun b σ₁ σ₂ hσ v hv ↦ ?_, fun σ hplay ↦ hwin σ fun v hqv ↦ ?_⟩
  · rw [dtreeBlockStrategy_apply, dtreeBlockStrategy_apply]
    exact dtree_eval_congr_of_respectsBlock (hblk v) fun u hu ↦ hσ u (hv ▸ hu)
  · rw [QuantifierPrefix.quant_apply] at hqv
    simpa [dtreeBlockStrategy_apply] using hplay (Φ.qprefix.blockOf v) hqv v rfl

/-- Every read-once Skolem decision-tree strategy yields a
`ProofComplexity.IsExistentialStrategy`. -/
theorem isExistentialStrategy_of_readOnceTreeStrategy {Φ : QCNF}
    {trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool}
    (h : IsReadOnceExistentialTreeStrategy Φ trees) :
    IsExistentialStrategy Φ (dtreeBlockStrategy Φ trees) := by
  rcases h with ⟨_, hblk, hwin⟩
  refine ⟨fun b σ₁ σ₂ hσ v hv ↦ ?_, fun σ hplay ↦ hwin σ fun v hqv ↦ ?_⟩
  · rw [dtreeBlockStrategy_apply, dtreeBlockStrategy_apply]
    exact dtree_eval_congr_of_respectsBlock (hblk v) fun u hu ↦ hσ u (hv ▸ hu)
  · rw [QuantifierPrefix.quant_apply] at hqv
    simpa [dtreeBlockStrategy_apply] using hplay (Φ.qprefix.blockOf v) hqv v rfl

/-- A read-once Herbrand decision-tree strategy refutes `Φ.evalFrom σ 0` for every initial
assignment `σ`. -/
theorem not_evalFrom_zero_of_readOnceForallTreeStrategy {Φ : QCNF}
    {trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool}
    (h : IsReadOnceForallTreeStrategy Φ trees) (σ : Fin Φ.numVars → Bool) :
    ¬ Φ.evalFrom σ 0 := by
  rw [QCNF.evalFrom_zero_iff_isTrue, ← QCNF.isFalse_iff, QCNF.isFalse_iff_exists_forallStrategy]
  exact ⟨dtreeBlockStrategy Φ trees, isForallStrategy_of_readOnceTreeStrategy h⟩

/-- A read-once Skolem decision-tree strategy certifies `Φ.evalFrom σ 0` for every initial
assignment `σ`. -/
theorem evalFrom_zero_of_readOnceExistentialTreeStrategy {Φ : QCNF}
    {trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool}
    (h : IsReadOnceExistentialTreeStrategy Φ trees) (σ : Fin Φ.numVars → Bool) :
    Φ.evalFrom σ 0 := by
  rw [QCNF.evalFrom_zero_iff_isTrue]
  exact QCNF.isTrue_of_exists_existentialStrategy
    ⟨dtreeBlockStrategy Φ trees, isExistentialStrategy_of_readOnceTreeStrategy h⟩

/-- Exact characterization of QCNF falsity via read-once block-respecting decision-tree Herbrand
strategies. -/
theorem qcnf_isFalse_iff_exists_readOnceForallTreeStrategy (Φ : QCNF) :
    Φ.IsFalse ↔
      ∃ trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool,
        IsReadOnceForallTreeStrategy Φ trees := by
  constructor
  · intro hfalse
    obtain ⟨strat, hdep, hwin⟩ := (QCNF.isFalse_iff_exists_forallStrategy Φ).mp hfalse
    let earlier : Fin Φ.numVars → List (Fin Φ.numVars) := fun v ↦
      (List.finRange Φ.numVars).filter fun u ↦
        decide ((Φ.qprefix.blockOf u).1 < (Φ.qprefix.blockOf v).1)
    let trees : Fin Φ.numVars → DTree (Fin Φ.numVars) Bool Bool := fun v ↦
      compileListTree (fun σ ↦ strat (Φ.qprefix.blockOf v) σ v) (earlier v) (fun _ ↦ false)
    have hnd : ∀ v : Fin Φ.numVars, (earlier v).Nodup := fun v ↦
      (List.nodup_finRange Φ.numVars).filter _
    have hmem_earlier : ∀ v u : Fin Φ.numVars,
        u ∈ earlier v ↔ (Φ.qprefix.blockOf u).1 < (Φ.qprefix.blockOf v).1 := by
      intro v u
      simp [earlier, List.mem_finRange]
    refine ⟨trees, ?_, ?_, ?_⟩
    · intro v
      exact isReadOnce_compileListTree _ _ (hnd v) _
    · intro v
      exact dtreeRespectsBlock_compileListTree Φ.qprefix _ _ _
        (fun u hu ↦ (hmem_earlier v u).mp hu) _
    · intro σ hplay
      apply hwin σ
      intro b hqb v hv
      have hqv : Φ.qprefix.quant v = .forall := by
        rw [QuantifierPrefix.quant_apply, hv, hqb]
      have hsv := hplay v hqv
      have heval : (trees v).eval σ = strat (Φ.qprefix.blockOf v) σ v := by
        rw [eval_compileListTree _ _ (hnd v)]
        apply hdep (Φ.qprefix.blockOf v) _ σ _ v rfl
        intro u hu
        simp [(hmem_earlier v u).mpr hu]
      rw [hsv, heval, hv]
  · rintro ⟨trees, h⟩
    rw [QCNF.isFalse_iff, ← QCNF.evalFrom_zero_iff_isTrue Φ (fun _ ↦ false)]
    exact not_evalFrom_zero_of_readOnceForallTreeStrategy h (fun _ ↦ false)

end StrategyTrees

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete unsatisfiable 1-variable CNF `{{x₀}, {¬x₀}}`. -/
def unitContradictionCNF : CNF 1 :=
  {{Literal.mk 0 true}, {Literal.mk 0 false}}

/-- Concrete 2-leaf read-once decision-tree refutation of `unitContradictionCNF`. -/
def unitContradictionTree : DTree (Fin 1) Bool (Clause 1) :=
  .node 0 fun b ↦
    if b then .leaf {Literal.mk 0 false} else .leaf {Literal.mk 0 true}

/-- `unitContradictionTree` is a valid read-once decision-tree refutation of
`unitContradictionCNF` with 2 leaves, 2 edges, and depth 1. -/
theorem unitContradiction_witness :
    IsDTreeCNFRefutation unitContradictionCNF unitContradictionTree ∧
      unitContradictionTree.IsReadOnce ∧
      unitContradictionTree.numLeaves = 2 ∧
      unitContradictionTree.numEdges = 2 ∧
      unitContradictionTree.depth = 1 := by
  refine ⟨fun σ ↦ ?_, ?_, by simp [unitContradictionTree],
    by simp [unitContradictionTree, DTree.numEdges_node, DTree.numEdges_leaf],
    by simp [unitContradictionTree, DTree.depth_node, DTree.depth_leaf]⟩
  · cases h : σ 0 <;>
      exact ⟨by simp [unitContradictionTree, unitContradictionCNF, h],
        by simp [unitContradictionTree, h, evalClause_eq_false_iff]⟩
  · rw [DTree.isReadOnce_def, unitContradictionTree, DTree.readOnce_node]
    exact ⟨by simp, fun b ↦ by cases b <;> simp⟩

/-- Concrete witness separating tautological and non-tautological purely universal QCNFs. -/
theorem exists_allForall_tautology_and_nonTautology :
    (ofAllForallCNF 1 ({{Literal.mk 0 true, Literal.mk 0 false}} : CNF 1)).IsTrue ∧
      ¬ (ofAllForallCNF 1 ({{Literal.mk 0 true}} : CNF 1)).IsTrue := by
  rw [qcnf_allForall_isTrue_iff_tautology, qcnf_allForall_isTrue_iff_tautology]
  refine ⟨fun σ C hC ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hC, evalClause_eq_true_iff]
    cases h : σ 0
    · exact ⟨Literal.mk 0 false, by simp, by simp [Literal.eval_mk_false, h]⟩
    · exact ⟨Literal.mk 0 true, by simp, by simp [Literal.eval_mk_true, h]⟩
  · have h0 := (CNF.satisfies_iff.mp (h (fun _ ↦ false))) {Literal.mk 0 true} (by simp)
    simp [evalClause_eq_true_iff] at h0

/-- Concrete alternating 2-block quantifier prefix `∃ x₀ ∀ x₁` on 2 variables. -/
@[expose] def existsForallTwoPrefix : QuantifierPrefix 2 where
  numBlocks := 2
  blockQuant := fun b ↦ if b.1 = 0 then .exists else .forall
  alternating := fun i hi ↦ by
    have hi0 : i = 0 := by omega
    subst hi0
    intro h; cases h
  blockOf := fun v ↦ v
  block_nonempty := fun b ↦ ⟨b, rfl⟩

/-- Concrete false alternating 2-block QCNF `∃ x₀ ∀ x₁, (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)` expressing
`∃ x₀ ∀ x₁, x₀ = x₁`. -/
@[expose] def existsForallEqQCNF : QCNF where
  numVars := 2
  qprefix := existsForallTwoPrefix
  matrix := {{Literal.mk 0 true, Literal.mk 1 false}, {Literal.mk 0 false, Literal.mk 1 true}}
  nonTautological := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
    · rw [Clause.isTautological_iff]
      rintro ⟨j, h1, h2⟩
      fin_cases j <;> simp at h1 h2

/-- Concrete read-once Herbrand tree strategy falsifying `existsForallEqQCNF` by setting
`x₁ = !x₀` via a 1-query read-once tree on `x₀`. -/
def negDictatorZeroTree : DTree (Fin 2) Bool Bool :=
  .node 0 fun b ↦ .leaf (!b)

/-- Non-vacuity witness for `IsReadOnceForallTreeStrategy` on a genuine 2-block alternating QCNF. -/
theorem exists_readOnceForallTreeStrategy_alternating_witness :
    IsReadOnceForallTreeStrategy existsForallEqQCNF
      (fun v : Fin 2 ↦ if v = 1 then negDictatorZeroTree else .leaf false) ∧
      existsForallEqQCNF.IsFalse := by
  have hstrat :
      IsReadOnceForallTreeStrategy existsForallEqQCNF
        (fun v : Fin 2 ↦ if v = 1 then negDictatorZeroTree else .leaf false) := by
    dsimp only [existsForallEqQCNF]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun σ hplay hsat ↦ ?_⟩
    · fin_cases v <;> dsimp only <;> split_ifs with h <;>
        first | exact absurd h (by decide) | simp |
          (rw [DTree.isReadOnce_def, negDictatorZeroTree, DTree.readOnce_node]; simp)
    · fin_cases v <;> dsimp only <;> split_ifs with h <;>
        first | exact absurd h (by decide) | simp [existsForallTwoPrefix, negDictatorZeroTree]
    · have hq1 : existsForallTwoPrefix.quant (1 : Fin 2) = .forall := by
        simp [existsForallTwoPrefix, QuantifierPrefix.quant_apply]
      have h1 : σ 1 = !σ 0 := by simpa [negDictatorZeroTree] using hplay 1 hq1
      cases h0 : σ 0
      · have hc := (CNF.satisfies_iff.mp hsat) {Literal.mk 0 true, Literal.mk 1 false} (by simp)
        simp [evalClause_eq_true_iff, h0, h1] at hc
      · have hc := (CNF.satisfies_iff.mp hsat) {Literal.mk 0 false, Literal.mk 1 true} (by simp)
        simp [evalClause_eq_true_iff, h0, h1] at hc
  exact ⟨hstrat, (qcnf_isFalse_iff_exists_readOnceForallTreeStrategy _).mpr ⟨_, hstrat⟩⟩

/-- Concrete true alternating 2-block QCNF `∀ x₀ ∃ x₁, (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)` expressing
`∀ x₀ ∃ x₁, x₀ = x₁`. -/
@[expose] def forallExistsEqQCNF : QCNF where
  numVars := 2
  qprefix := dualQuantifierPrefix existsForallTwoPrefix
  matrix := {{Literal.mk 0 true, Literal.mk 1 false}, {Literal.mk 0 false, Literal.mk 1 true}}
  nonTautological := existsForallEqQCNF.nonTautological

/-- Concrete read-once Skolem tree strategy certifying `forallExistsEqQCNF` by setting
`x₁ = x₀` via a 1-query read-once tree on `x₀`. -/
def idDictatorZeroTree : DTree (Fin 2) Bool Bool :=
  .node 0 fun b ↦ .leaf b

/-- Non-vacuity witness for `IsReadOnceExistentialTreeStrategy` on a genuine 2-block alternating
QCNF. -/
theorem exists_readOnceExistentialTreeStrategy_alternating_witness :
    IsReadOnceExistentialTreeStrategy forallExistsEqQCNF
      (fun v : Fin 2 ↦ if v = 1 then idDictatorZeroTree else .leaf false) ∧
      forallExistsEqQCNF.IsTrue := by
  have hstrat :
      IsReadOnceExistentialTreeStrategy forallExistsEqQCNF
        (fun v : Fin 2 ↦ if v = 1 then idDictatorZeroTree else .leaf false) := by
    dsimp only [forallExistsEqQCNF]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun σ hplay ↦ ?_⟩
    · fin_cases v <;> dsimp only <;> split_ifs with h <;>
        first | exact absurd h (by decide) | simp |
          (rw [DTree.isReadOnce_def, idDictatorZeroTree, DTree.readOnce_node]; simp)
    · fin_cases v <;> dsimp only <;> split_ifs with h <;>
        first | exact absurd h (by decide) | simp [existsForallTwoPrefix, idDictatorZeroTree]
    · have hq1 : (dualQuantifierPrefix existsForallTwoPrefix).quant (1 : Fin 2) = .exists := by
        simp [existsForallTwoPrefix, QuantifierPrefix.quant_apply]
      have h1 : σ 1 = σ 0 := by simpa [idDictatorZeroTree] using hplay 1 hq1
      rw [CNF.satisfies_iff]
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> rw [evalClause_eq_true_iff] <;> cases h0 : σ 0
      · exact ⟨Literal.mk 1 false, by simp, by simp [Literal.eval_mk_false, h1, h0]⟩
      · exact ⟨Literal.mk 0 true, by simp, by simp [Literal.eval_mk_true, h0]⟩
      · exact ⟨Literal.mk 0 false, by simp, by simp [Literal.eval_mk_false, h0]⟩
      · exact ⟨Literal.mk 1 true, by simp, by simp [Literal.eval_mk_true, h1, h0]⟩
  refine ⟨hstrat, ?_⟩
  rw [← QCNF.evalFrom_zero_iff_isTrue _ (fun _ ↦ false)]
  exact evalFrom_zero_of_readOnceExistentialTreeStrategy hstrat _

end Witnesses

end Computability.DTreeQBFCookReckhowInterop
