module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Decision Tree Ensembles, Read-Once Trees, and Root-to-Leaf Paths

This module extends the canonical deterministic decision tree carrier `QueryComplexity.DTree` with
edge counts, read-once predicates, root-to-leaf path decompositions, smallest-index deterministic
argmax on `Fin c`, majority-voting tree ensembles, and rational-weighted tree ensembles. All
results are proved under standard Lean axioms.

## Main declarations

- `QueryComplexity.DTree.numEdges`, `QueryComplexity.DTree.numEdges_eq_of_numLeaves`,
  `QueryComplexity.DTree.numLeaves_le_numEdges_add_one`: edge count of a decision tree over a
  finite answer alphabet and its exact relation to leaf count.
- `QueryComplexity.DTree.ReadOnce`, `QueryComplexity.DTree.IsReadOnce`,
  `QueryComplexity.DTree.depth_le_card_of_readOnce`: read-once predicate forbidding repeated
  queries along any root-to-leaf path, and the resulting depth bound `T.depth ≤ Fintype.card I`.
- `QueryComplexity.DTree.Path`, `QueryComplexity.DTree.Path.Matches`,
  `QueryComplexity.DTree.paths`, `QueryComplexity.DTree.finPaths`,
  `QueryComplexity.DTree.eval_eq_label_of_mem_paths`,
  `QueryComplexity.DTree.existsUnique_idx_paths_matches`,
  `QueryComplexity.DTree.existsUnique_mem_paths_matches`: root-to-leaf path extraction and
  partitioning of the input space `I → A`.
- `QueryComplexity.argmaxFin`, `QueryComplexity.le_score_argmaxFin`,
  `QueryComplexity.argmaxFin_le_of_eq`, `QueryComplexity.argmaxFin_eq_iff`,
  `QueryComplexity.argmaxFin_comp_strictMono`: computable smallest-index argmax on `Fin c` for any
  linearly ordered score type.
- `QueryComplexity.MajorityTreeEnsemble`, `QueryComplexity.MajorityTreeEnsemble.voteCount`,
  `QueryComplexity.MajorityTreeEnsemble.eval`, `QueryComplexity.MajorityTreeEnsemble.IsReadOnce`,
  `QueryComplexity.MajorityTreeEnsemble.size`,
  `QueryComplexity.MajorityTreeEnsemble.eval_singleton`: majority-voting decision tree ensembles.
- `QueryComplexity.WeightedTreeEnsemble`, `QueryComplexity.WeightedTreeEnsemble.classWeight`,
  `QueryComplexity.WeightedTreeEnsemble.eval`, `QueryComplexity.WeightedTreeEnsemble.IsReadOnce`,
  `QueryComplexity.WeightedTreeEnsemble.size`,
  `QueryComplexity.MajorityTreeEnsemble.toWeighted`,
  `QueryComplexity.MajorityTreeEnsemble.classWeight_toWeighted`,
  `QueryComplexity.MajorityTreeEnsemble.eval_toWeighted`: rational-weighted tree ensembles and
  faithfulness of the unit-weight embedding.
- `QueryComplexity.bitTree`, `QueryComplexity.maj3Ensemble`,
  `QueryComplexity.maj3Ensemble_isReadOnce`, `QueryComplexity.maj3Ensemble_size`,
  `QueryComplexity.maj3Ensemble_eval_eq`: concrete 3-tree read-once majority ensemble witness on
  `Fin 3 → Bool`.
-/

public section

namespace QueryComplexity

variable {I A O : Type*}

/-! ### Edge Counts of Decision Trees -/

section NumEdges

/-- Total number of directed edges in a decision tree `T : DTree I A O` over a finite answer
alphabet `A`. -/
def DTree.numEdges [Fintype A] : DTree I A O → ℕ
  | .leaf _ => 0
  | .node _ k => Fintype.card A + ∑ a : A, (k a).numEdges

/-- Definitional unfolding of `QueryComplexity.DTree.numEdges`. -/
lemma DTree.numEdges_def [Fintype A] (tree : DTree I A O) :
    tree.numEdges =
      match tree with
      | .leaf _ => 0
      | .node _ k => Fintype.card A + ∑ a : A, (k a).numEdges := by
  cases tree <;> rfl

/-- A leaf node has `0` edges. -/
@[simp, grind =]
lemma DTree.numEdges_leaf [Fintype A] (o : O) :
    (DTree.leaf o : DTree I A O).numEdges = 0 := by
  rfl

/-- The edge count of an internal node equals `|A|` plus the sum of subtree edge counts. -/
@[simp, grind =]
lemma DTree.numEdges_node [Fintype A] (i : I) (k : A → DTree I A O) :
    (DTree.node i k).numEdges = Fintype.card A + ∑ a : A, (k a).numEdges := by
  rfl

/-- Exact linear identity relating the edge count and leaf count of any decision tree over a
finite answer alphabet `A`: `(|A| - 1) * numEdges + |A| = |A| * numLeaves`. -/
theorem DTree.numEdges_eq_of_numLeaves [Fintype A] (T : DTree I A O) :
    (Fintype.card A - 1) * T.numEdges + Fintype.card A = Fintype.card A * T.numLeaves := by
  induction T with
  | leaf o =>
    simp
  | node i k ih =>
    simp only [DTree.numEdges_node, DTree.numLeaves_node, Finset.mul_sum]
    have hcard : (Fintype.card A - 1) * Fintype.card A + Fintype.card A =
        ∑ _a : A, Fintype.card A := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      cases h : Fintype.card A with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    calc
      (Fintype.card A - 1) * (Fintype.card A + ∑ a : A, (k a).numEdges) + Fintype.card A
          = ((Fintype.card A - 1) * Fintype.card A + Fintype.card A) +
              ∑ a : A, (Fintype.card A - 1) * (k a).numEdges := by
            rw [Nat.mul_add, Finset.mul_sum]
            omega
      _ = (∑ _a : A, Fintype.card A) + ∑ a : A, (Fintype.card A - 1) * (k a).numEdges := by
            rw [hcard]
      _ = ∑ a : A, ((Fintype.card A - 1) * (k a).numEdges + Fintype.card A) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            omega
      _ = ∑ a : A, Fintype.card A * (k a).numLeaves := by
            refine Finset.sum_congr rfl fun a _ ↦ ih a

/-- Every decision tree over a finite answer alphabet satisfies `numLeaves ≤ numEdges + 1`. -/
theorem DTree.numLeaves_le_numEdges_add_one [Fintype A] (T : DTree I A O) :
    T.numLeaves ≤ T.numEdges + 1 := by
  induction T with
  | leaf o =>
    simp
  | node i k ih =>
    simp only [DTree.numLeaves_node, DTree.numEdges_node]
    have hsum : ∑ a : A, (k a).numLeaves ≤ ∑ a : A, ((k a).numEdges + 1) :=
      Finset.sum_le_sum fun a _ ↦ ih a
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    omega

end NumEdges

/-! ### Read-Once Decision Trees -/

section ReadOnce

/-- Predicate stating that `T` queries no index already in `seen` and queries each index at most
once along every root-to-leaf path. -/
def DTree.ReadOnce [DecidableEq I] : Finset I → DTree I A O → Prop
  | _, .leaf _ => True
  | seen, .node i k => i ∉ seen ∧ ∀ a, DTree.ReadOnce (insert i seen) (k a)

/-- Definitional unfolding of `QueryComplexity.DTree.ReadOnce`. -/
lemma DTree.readOnce_def [DecidableEq I] (seen : Finset I) (tree : DTree I A O) :
    tree.ReadOnce seen =
      match tree with
      | .leaf _ => True
      | .node i k => i ∉ seen ∧ ∀ a, (k a).ReadOnce (insert i seen) := by
  cases tree <;> rfl

/-- Every leaf node is read-once with respect to any set of previously queried indices. -/
@[simp, grind =]
lemma DTree.readOnce_leaf [DecidableEq I] (seen : Finset I) (o : O) :
    (DTree.leaf o : DTree I A O).ReadOnce seen ↔ True := by
  exact Iff.rfl

/-- An internal query node is read-once relative to `seen` iff its queried index is not in `seen`
and every child subtree is read-once relative to `insert i seen`. -/
@[simp, grind =]
lemma DTree.readOnce_node [DecidableEq I] (seen : Finset I) (i : I) (k : A → DTree I A O) :
    (DTree.node i k).ReadOnce seen ↔ i ∉ seen ∧ ∀ a, (k a).ReadOnce (insert i seen) := by
  exact Iff.rfl

/-- A decision tree is read-once if no root-to-leaf path queries the same index twice. -/
def DTree.IsReadOnce [DecidableEq I] (T : DTree I A O) : Prop :=
  T.ReadOnce ∅

/-- Definitional unfolding of `QueryComplexity.DTree.IsReadOnce`. -/
lemma DTree.isReadOnce_def [DecidableEq I] (T : DTree I A O) :
    T.IsReadOnce = T.ReadOnce ∅ := by
  rfl

/-- Every leaf decision tree is read-once. -/
@[simp]
lemma DTree.isReadOnce_leaf [DecidableEq I] (o : O) :
    (DTree.leaf o : DTree I A O).IsReadOnce := by
  trivial

/-- Every single-query dictator decision tree is read-once. -/
@[simp]
lemma DTree.isReadOnce_dictator [DecidableEq I] (i : I) :
    (DTree.dictator i).IsReadOnce := by
  rw [DTree.isReadOnce_def, DTree.dictator_def, DTree.readOnce_node]
  exact ⟨Finset.notMem_empty i, fun _ ↦ trivial⟩

private lemma DTree.depth_add_card_le_of_readOnce [DecidableEq I] [Fintype I] [Fintype A]
    (T : DTree I A O) :
    ∀ (seen : Finset I), T.ReadOnce seen → T.depth + seen.card ≤ Fintype.card I := by
  induction T with
  | leaf o =>
    intro seen _
    simpa using Finset.card_le_univ seen
  | node i k ih =>
    intro seen hro
    rw [DTree.readOnce_node] at hro
    rcases hro with ⟨hi, hsub⟩
    have hcard_ins : (insert i seen).card = seen.card + 1 := Finset.card_insert_of_notMem hi
    have hle_univ : seen.card + 1 ≤ Fintype.card I := by
      rw [← hcard_ins]
      exact Finset.card_le_univ _
    have hsup : (Finset.univ.sup fun a : A ↦ (k a).depth) ≤ Fintype.card I - (seen.card + 1) := by
      refine Finset.sup_le fun a _ ↦ ?_
      have hrec := ih a (insert i seen) (hsub a)
      rw [hcard_ins] at hrec
      omega
    rw [DTree.depth_node]
    omega

/-- A read-once decision tree over a finite index set `I` and finite answer alphabet `A` has
worst-case depth at most `Fintype.card I`. -/
theorem DTree.depth_le_card_of_readOnce [DecidableEq I] [Fintype I] [Fintype A]
    {T : DTree I A O} (h : T.IsReadOnce) :
    T.depth ≤ Fintype.card I := by
  have hbound := DTree.depth_add_card_le_of_readOnce T ∅ h
  simpa using hbound

end ReadOnce

/-! ### Root-to-Leaf Path Decomposition -/

section Paths

/-- A root-to-leaf path in a decision tree, recording the sequence of queried `(index, answer)`
constraints and the terminal leaf label. -/
@[ext]
structure DTree.Path (I A O : Type*) where
  /-- Ordered list of `(index, answer)` constraints along the path. -/
  constraints : List (I × A)
  /-- Output label at the terminal leaf. -/
  label : O

/-- Input `x : I → A` matches a path `p` when `x` satisfies every `(index, answer)` constraint in
`p.constraints`. -/
def DTree.Path.Matches (p : DTree.Path I A O) (x : I → A) : Prop :=
  ∀ kv ∈ p.constraints, x kv.1 = kv.2

/-- Definitional unfolding of `QueryComplexity.DTree.Path.Matches`. -/
lemma DTree.Path.matches_def (p : DTree.Path I A O) (x : I → A) :
    p.Matches x = ∀ kv ∈ p.constraints, x kv.1 = kv.2 := by
  rfl

/-- Characterization of path matching in terms of path constraints. -/
lemma DTree.Path.matches_iff (p : DTree.Path I A O) (x : I → A) :
    p.Matches x ↔ ∀ kv ∈ p.constraints, x kv.1 = kv.2 := by
  exact Iff.rfl

/-- An empty constraint list matches every input. -/
@[simp, grind =]
lemma DTree.Path.matches_nil (o : O) (x : I → A) :
    (⟨[], o⟩ : DTree.Path I A O).Matches x ↔ True := by
  simp [DTree.Path.matches_iff]

/-- Prepending a constraint `(i, a)` matches `x` iff `x i = a` and the tail matches `x`. -/
@[simp, grind =]
lemma DTree.Path.matches_cons (i : I) (a : A) (cs : List (I × A)) (o : O) (x : I → A) :
    (⟨(i, a) :: cs, o⟩ : DTree.Path I A O).Matches x ↔
      x i = a ∧ (⟨cs, o⟩ : DTree.Path I A O).Matches x := by
  simp [DTree.Path.matches_iff]

/-- Enumerates all root-to-leaf paths of `T : DTree I A O` using the branch ordering `enumA`. -/
def DTree.paths (enumA : List A) : DTree I A O → List (DTree.Path I A O)
  | .leaf o => [⟨[], o⟩]
  | .node i k =>
    enumA.flatMap fun a ↦
      ((k a).paths enumA).map fun p ↦ ⟨(i, a) :: p.constraints, p.label⟩

/-- Definitional unfolding of `QueryComplexity.DTree.paths`. -/
lemma DTree.paths_def (enumA : List A) (tree : DTree I A O) :
    tree.paths enumA =
      match tree with
      | .leaf o => [⟨[], o⟩]
      | .node i k =>
        enumA.flatMap fun a ↦
          ((k a).paths enumA).map fun p ↦ ⟨(i, a) :: p.constraints, p.label⟩ := by
  cases tree <;> rfl

/-- The path list of a leaf consists of the single unconstrained path with that leaf's label. -/
@[simp, grind =]
lemma DTree.paths_leaf (enumA : List A) (o : O) :
    (DTree.leaf o : DTree I A O).paths enumA = [⟨[], o⟩] := by
  rfl

/-- The path list of an internal node prepends `(i, a)` to every path of branch `k a`. -/
@[simp, grind =]
lemma DTree.paths_node (enumA : List A) (i : I) (k : A → DTree I A O) :
    (DTree.node i k).paths enumA =
      enumA.flatMap fun a ↦
        ((k a).paths enumA).map fun p ↦ ⟨(i, a) :: p.constraints, p.label⟩ := by
  rfl

/-- Root-to-leaf path enumeration for a decision tree with finite answer alphabet `Fin k`,
ordered by `List.finRange k`. -/
def DTree.finPaths {k : ℕ} (T : DTree I (Fin k) O) : List (DTree.Path I (Fin k) O) :=
  T.paths (List.finRange k)

/-- Definitional unfolding of `QueryComplexity.DTree.finPaths`. -/
lemma DTree.finPaths_def {k : ℕ} (T : DTree I (Fin k) O) :
    T.finPaths = T.paths (List.finRange k) := by
  rfl

/-- If an input `x` matches a path `p` extracted from `T`, then `T.eval x` equals `p.label`. -/
theorem DTree.eval_eq_label_of_mem_paths (enumA : List A) {T : DTree I A O}
    {p : DTree.Path I A O} {x : I → A} (hp : p ∈ T.paths enumA) (hm : p.Matches x) :
    T.eval x = p.label := by
  induction T generalizing p with
  | leaf o =>
    simp only [DTree.paths_leaf, List.mem_singleton] at hp
    subst hp
    rfl
  | node i k ih =>
    simp only [DTree.paths_node, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨a, _, q, hq, rfl⟩
    rw [DTree.Path.matches_cons] at hm
    rcases hm with ⟨hxi, hqm⟩
    rw [DTree.eval_node, hxi]
    exact ih a (p := q) hq hqm

private lemma existsUnique_idx_of_eq {α : Type*} {P : α → Prop} {l₁ l₂ : List α} (h : l₁ = l₂) :
    (∃! idx : Fin l₁.length, P l₁[idx]) → (∃! idx : Fin l₂.length, P l₂[idx]) := by
  subst h
  exact id

private lemma existsUnique_idx_append_left {α : Type*} {P : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∃! idx : Fin l₁.length, P l₁[idx])
    (h₂ : ∀ y ∈ l₂, ¬ P y) :
    ∃! idx : Fin (l₁ ++ l₂).length, P (l₁ ++ l₂)[idx] := by
  rcases h₁ with ⟨idx₁, hP₁, huniq₁⟩
  refine ⟨⟨idx₁.val, by simp [Nat.lt_add_right _ idx₁.isLt]⟩, ?_, ?_⟩
  · simpa [List.getElem_append_left idx₁.isLt] using hP₁
  · intro idx hP
    by_cases hlt : idx.val < l₁.length
    · have hP' : P l₁[idx.val] := by
        have hget : (l₁ ++ l₂)[idx.val] = l₁[idx.val] := List.getElem_append_left hlt
        exact hget ▸ hP
      have heq := huniq₁ ⟨idx.val, hlt⟩ hP'
      have hval : idx.val = idx₁.val := congrArg Fin.val heq
      exact Fin.ext hval
    · exfalso
      have hge : l₁.length ≤ idx.val := Nat.le_of_not_lt hlt
      have hsub : idx.val - l₁.length < l₂.length := by
        have hlt' := idx.isLt
        have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
        omega
      have hget : (l₁ ++ l₂)[idx.val] = l₂[idx.val - l₁.length] := List.getElem_append_right hge
      have hP' : P l₂[idx.val - l₁.length] := hget ▸ hP
      exact h₂ _ (List.getElem_mem hsub) hP'

private lemma existsUnique_idx_append_right {α : Type*} {P : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ y ∈ l₁, ¬ P y)
    (h₂ : ∃! idx : Fin l₂.length, P l₂[idx]) :
    ∃! idx : Fin (l₁ ++ l₂).length, P (l₁ ++ l₂)[idx] := by
  rcases h₂ with ⟨idx₂, hP₂, huniq₂⟩
  refine ⟨⟨l₁.length + idx₂.val, by simp [Nat.add_lt_add_left idx₂.isLt]⟩, ?_, ?_⟩
  · have hge : l₁.length ≤ l₁.length + idx₂.val := Nat.le_add_right _ _
    simpa [List.getElem_append_right hge] using hP₂
  · intro idx hP
    by_cases hlt : idx.val < l₁.length
    · exfalso
      have hget : (l₁ ++ l₂)[idx.val] = l₁[idx.val] := List.getElem_append_left hlt
      have hP' : P l₁[idx.val] := hget ▸ hP
      exact h₁ _ (List.getElem_mem hlt) hP'
    · have hge : l₁.length ≤ idx.val := Nat.le_of_not_lt hlt
      have hsub : idx.val - l₁.length < l₂.length := by
        have hlt' := idx.isLt
        have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
        omega
      have hget : (l₁ ++ l₂)[idx.val] = l₂[idx.val - l₁.length] := List.getElem_append_right hge
      have hP' : P l₂[idx.val - l₁.length] := hget ▸ hP
      have heq := huniq₂ ⟨idx.val - l₁.length, hsub⟩ hP'
      have hval : idx.val - l₁.length = idx₂.val := congrArg Fin.val heq
      exact Fin.ext (by dsimp; omega)

private lemma existsUnique_idx_flatMap {α β : Type*} {P : β → Prop} {f : α → List β}
    {a₀ : α} :
    ∀ {l : List α}, l.Nodup → a₀ ∈ l →
      (∃! idx : Fin (f a₀).length, P (f a₀)[idx]) →
      (∀ a ∈ l, a ≠ a₀ → ∀ y ∈ f a, ¬ P y) →
      ∃! idx : Fin (l.flatMap f).length, P (l.flatMap f)[idx]
  | [], _, hmem, _, _ => absurd hmem List.not_mem_nil
  | a :: as, hnd, hmem, huniq, hdisj => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not_mem, hnd_as⟩
    refine existsUnique_idx_of_eq (List.flatMap_cons).symm ?_
    by_cases heq : a = a₀
    · subst heq
      refine existsUnique_idx_append_left huniq ?_
      intro y hy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨a', ha', hy'⟩
      have hne : a' ≠ a := fun h ↦ ha_not_mem (h ▸ ha')
      exact hdisj a' (List.mem_cons_of_mem a ha') hne y hy'
    · have hmem_as : a₀ ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl heq
        · exact h
      refine existsUnique_idx_append_right (hdisj a List.mem_cons_self heq) ?_
      exact existsUnique_idx_flatMap hnd_as hmem_as huniq fun a' ha' ↦
        hdisj a' (List.mem_cons_of_mem a ha')

/-- When `enumA` is duplicate-free and contains every element of `A`, every input `x : I → A`
matches a unique index in `T.paths enumA`. -/
theorem DTree.existsUnique_idx_paths_matches {enumA : List A} (hnd : enumA.Nodup)
    (hmem : ∀ a : A, a ∈ enumA) (T : DTree I A O) (x : I → A) :
    ∃! idx : Fin (T.paths enumA).length, (T.paths enumA)[idx].Matches x := by
  induction T with
  | leaf o =>
    refine existsUnique_idx_of_eq (P := fun p ↦ p.Matches x) (DTree.paths_leaf enumA o).symm ?_
    refine ⟨⟨0, by simp⟩, by simp, fun idx _ ↦ Fin.ext ?_⟩
    have hlt := idx.isLt
    simp only [List.length_singleton] at hlt
    dsimp
    omega
  | node i k ih =>
    refine existsUnique_idx_of_eq (P := fun p ↦ p.Matches x) (DTree.paths_node enumA i k).symm ?_
    let f : A → List (DTree.Path I A O) :=
      fun a ↦ ((k a).paths enumA).map fun p ↦ ⟨(i, a) :: p.constraints, p.label⟩
    have huniq_xi : ∃! idx : Fin (f (x i)).length, (f (x i))[idx].Matches x := by
      rcases ih (x i) with ⟨idx₀, hm₀, huniq₀⟩
      refine ⟨⟨idx₀.val, by simp [f]⟩, ?_, ?_⟩
      · simpa [f] using hm₀
      · intro idx hm
        have hlt : idx.val < ((k (x i)).paths enumA).length := by
          simpa [f] using idx.isLt
        have hm' : ((k (x i)).paths enumA)[idx.val].Matches x := by
          simpa [f] using hm
        have hval : idx.val = idx₀.val := congrArg Fin.val (huniq₀ ⟨idx.val, hlt⟩ hm')
        exact Fin.ext hval
    refine existsUnique_idx_flatMap (P := fun p ↦ p.Matches x) (f := f) (a₀ := x i)
      hnd (hmem (x i)) huniq_xi ?_
    intro a _ hne p hp hm
    simp only [f, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩
    rw [DTree.Path.matches_cons] at hm
    exact hne hm.1.symm

/-- When `enumA` is duplicate-free and complete, every input `x : I → A` matches a unique path
`p ∈ T.paths enumA`. -/
theorem DTree.existsUnique_mem_paths_matches {enumA : List A} (hnd : enumA.Nodup)
    (hmem : ∀ a : A, a ∈ enumA) (T : DTree I A O) (x : I → A) :
    ∃! p : DTree.Path I A O, p ∈ T.paths enumA ∧ p.Matches x := by
  rcases DTree.existsUnique_idx_paths_matches hnd hmem T x with ⟨idx, hm, huniq⟩
  refine ⟨(T.paths enumA)[idx], ⟨List.getElem_mem _, hm⟩, ?_⟩
  intro p ⟨hp, hpm⟩
  rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
  have heq : (⟨j, hj⟩ : Fin (T.paths enumA).length) = idx := huniq ⟨j, hj⟩ hpm
  exact congrArg (fun t : Fin (T.paths enumA).length ↦ (T.paths enumA)[t]) heq

/-- Every input `x : I → Fin k` matches a unique path index in `T.finPaths`. -/
theorem DTree.existsUnique_idx_finPaths_matches {k : ℕ} (T : DTree I (Fin k) O)
    (x : I → Fin k) :
    ∃! idx : Fin T.finPaths.length, T.finPaths[idx].Matches x :=
  DTree.existsUnique_idx_paths_matches (List.nodup_finRange k) (List.mem_finRange) T x

/-- Every input `x : I → Fin k` matches a unique path in `T.finPaths`. -/
theorem DTree.existsUnique_mem_finPaths_matches {k : ℕ} (T : DTree I (Fin k) O)
    (x : I → Fin k) :
    ∃! p : DTree.Path I (Fin k) O, p ∈ T.finPaths ∧ p.Matches x :=
  DTree.existsUnique_mem_paths_matches (List.nodup_finRange k) (List.mem_finRange) T x

end Paths

/-! ### Deterministic Smallest-Index Argmax on `Fin c` -/

section ArgmaxFin

/-- Computable deterministic argmax on `Fin c` for a linearly ordered score type `R`, breaking
ties in favor of the smallest index. -/
def argmaxFin {c : ℕ} [NeZero c] {R : Type*} [LinearOrder R] (score : Fin c → R) : Fin c :=
  (List.finRange c).foldl (fun best j ↦ if score best < score j then j else best)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩

/-- Definitional unfolding of `QueryComplexity.argmaxFin`. -/
lemma argmaxFin_def {c : ℕ} [NeZero c] {R : Type*} [LinearOrder R] (score : Fin c → R) :
    argmaxFin score =
      (List.finRange c).foldl (fun best j ↦ if score best < score j then j else best)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩ := by
  rfl

private lemma foldl_argmax_spec {c : ℕ} {R : Type*} [LinearOrder R] (score : Fin c → R) :
    ∀ (l : List (Fin c)) (init : Fin c),
      l.Pairwise (· < ·) → (∀ j ∈ l, init ≤ j) →
      let res := l.foldl (fun best j ↦ if score best < score j then j else best) init
      (score init ≤ score res ∧ ∀ j ∈ l, score j ≤ score res) ∧
      ((score init = score res → res ≤ init) ∧ ∀ j ∈ l, score j = score res → res ≤ j)
  | [], init, _, _ => by
    exact ⟨⟨le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩,
      ⟨fun _ ↦ le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩⟩
  | a :: as, init, hpw, hle => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨ha_lt, hpw_as⟩
    have hinit_le_a : init ≤ a := hle a List.mem_cons_self
    change (score init ≤ score (as.foldl (fun best j ↦ if score best < score j then j else best)
          (if score init < score a then a else init)) ∧
        ∀ j ∈ a :: as, score j ≤
          score (as.foldl (fun best j ↦ if score best < score j then j else best)
            (if score init < score a then a else init))) ∧
      ((score init = score (as.foldl (fun best j ↦ if score best < score j then j else best)
            (if score init < score a then a else init)) →
          as.foldl (fun best j ↦ if score best < score j then j else best)
            (if score init < score a then a else init) ≤ init) ∧
        ∀ j ∈ a :: as,
          score j = score (as.foldl (fun best j ↦ if score best < score j then j else best)
            (if score init < score a then a else init)) →
          as.foldl (fun best j ↦ if score best < score j then j else best)
            (if score init < score a then a else init) ≤ j)
    by_cases hlt : score init < score a
    · simp only [hlt, ↓reduceIte]
      have hle_a : ∀ j ∈ as, a ≤ j := fun j hj ↦ le_of_lt (ha_lt j hj)
      rcases foldl_argmax_spec score as a hpw_as hle_a with
        ⟨⟨ha_le, has_le⟩, ⟨ha_min, has_min⟩⟩
      refine ⟨⟨le_trans (le_of_lt hlt) ha_le, ?_⟩, ⟨?_, ?_⟩⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ha_le
        · exact has_le j hj'
      · intro heq
        exact absurd (heq ▸ ha_le) (not_le_of_gt hlt)
      · intro j hj heq
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ha_min heq
        · exact has_min j hj' heq
    · simp only [hlt, ↓reduceIte]
      have ha_le_init : score a ≤ score init := not_lt.mp hlt
      have hle_init : ∀ j ∈ as, init ≤ j := fun j hj ↦ hle j (List.mem_cons_of_mem a hj)
      rcases foldl_argmax_spec score as init hpw_as hle_init with
        ⟨⟨hinit_le, has_le⟩, ⟨hinit_min, has_min⟩⟩
      refine ⟨⟨hinit_le, ?_⟩, ⟨hinit_min, ?_⟩⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact le_trans ha_le_init hinit_le
        · exact has_le j hj'
      · intro j hj heq
        rcases List.mem_cons.mp hj with rfl | hj'
        · have hinit_eq : score init = score (as.foldl _ init) :=
            le_antisymm hinit_le (heq ▸ ha_le_init)
          exact le_trans (hinit_min hinit_eq) hinit_le_a
        · exact has_min j hj' heq

/-- Every index `j : Fin c` has score at most `score (argmaxFin score)`. -/
theorem le_score_argmaxFin {c : ℕ} [NeZero c] {R : Type*} [LinearOrder R]
    (score : Fin c → R) (j : Fin c) :
    score j ≤ score (argmaxFin score) := by
  have hspec := foldl_argmax_spec score (List.finRange c)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩
    (List.pairwise_lt_finRange c) (fun _ _ ↦ Nat.zero_le _)
  exact hspec.1.2 j (List.mem_finRange j)

/-- Any index `j : Fin c` achieving the maximum score satisfies `argmaxFin score ≤ j`. -/
theorem argmaxFin_le_of_eq {c : ℕ} [NeZero c] {R : Type*} [LinearOrder R]
    (score : Fin c → R) {j : Fin c} (hj : score j = score (argmaxFin score)) :
    argmaxFin score ≤ j := by
  have hspec := foldl_argmax_spec score (List.finRange c)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩
    (List.pairwise_lt_finRange c) (fun _ _ ↦ Nat.zero_le _)
  exact hspec.2.2 j (List.mem_finRange j) hj

/-- Unique characterization of `argmaxFin score` as the least maximizer of `score`. -/
theorem argmaxFin_eq_iff {c : ℕ} [NeZero c] {R : Type*} [LinearOrder R]
    (score : Fin c → R) (i : Fin c) :
    argmaxFin score = i ↔
      (∀ j : Fin c, score j ≤ score i) ∧ (∀ j : Fin c, score j = score i → i ≤ j) := by
  constructor
  · rintro rfl
    exact ⟨le_score_argmaxFin score, fun j hj ↦ argmaxFin_le_of_eq score hj⟩
  · rintro ⟨hmax, hmin⟩
    have hscore_eq : score (argmaxFin score) = score i :=
      le_antisymm (hmax (argmaxFin score)) (le_score_argmaxFin score i)
    exact le_antisymm (argmaxFin_le_of_eq score hscore_eq.symm) (hmin (argmaxFin score) hscore_eq)

/-- Composing a score function with a strictly monotone map preserves `argmaxFin`. -/
theorem argmaxFin_comp_strictMono {c : ℕ} [NeZero c] {R S : Type*} [LinearOrder R] [LinearOrder S]
    {f : R → S} (hf : StrictMono f) (score : Fin c → R) :
    argmaxFin (fun j ↦ f (score j)) = argmaxFin score := by
  rw [argmaxFin_eq_iff]
  refine ⟨fun j ↦ hf.monotone (le_score_argmaxFin score j), fun j hj ↦ ?_⟩
  exact argmaxFin_le_of_eq score (hf.injective hj)

end ArgmaxFin

/-! ### Majority-Voting Decision Tree Ensembles -/

section MajorityEnsemble

/-- A finite ensemble of `c`-class deterministic decision trees combined by majority voting. -/
@[ext]
structure MajorityTreeEnsemble (I A : Type*) (c : ℕ) where
  /-- List of constituent decision trees predicting classes in `Fin c`. -/
  trees : List (DTree I A (Fin c))

namespace MajorityTreeEnsemble

/-- Number of trees in `E` predicting class `j` on input `x`. -/
def voteCount {c : ℕ} (E : MajorityTreeEnsemble I A c) (x : I → A) (j : Fin c) : ℕ :=
  E.trees.countP fun T ↦ decide (T.eval x = j)

/-- Definitional unfolding of `QueryComplexity.MajorityTreeEnsemble.voteCount`. -/
lemma voteCount_def {c : ℕ} (E : MajorityTreeEnsemble I A c) (x : I → A) (j : Fin c) :
    E.voteCount x j = E.trees.countP (fun T ↦ decide (T.eval x = j)) := by
  rfl

/-- An empty ensemble casts `0` votes for every class. -/
@[simp, grind =]
lemma voteCount_nil {c : ℕ} (x : I → A) (j : Fin c) :
    (⟨[]⟩ : MajorityTreeEnsemble I A c).voteCount x j = 0 := by
  rfl

/-- Prepending a tree increments the vote count for class `j` iff that tree outputs `j`. -/
@[simp, grind =]
lemma voteCount_cons {c : ℕ} (T : DTree I A (Fin c)) (Ts : List (DTree I A (Fin c)))
    (x : I → A) (j : Fin c) :
    (⟨T :: Ts⟩ : MajorityTreeEnsemble I A c).voteCount x j =
      (if T.eval x = j then 1 else 0) + (⟨Ts⟩ : MajorityTreeEnsemble I A c).voteCount x j := by
  by_cases h : T.eval x = j <;> simp [voteCount_def, h, Nat.add_comm]

/-- Class predicted by a majority-voting ensemble `E` on input `x`, breaking ties by smallest
class index. -/
def eval {c : ℕ} [NeZero c] (E : MajorityTreeEnsemble I A c) (x : I → A) : Fin c :=
  argmaxFin (E.voteCount x)

/-- Definitional unfolding of `QueryComplexity.MajorityTreeEnsemble.eval`. -/
lemma eval_def {c : ℕ} [NeZero c] (E : MajorityTreeEnsemble I A c) (x : I → A) :
    E.eval x = argmaxFin (E.voteCount x) := by
  rfl

/-- Predicate stating that every tree in the ensemble is read-once. -/
def IsReadOnce [DecidableEq I] {c : ℕ} (E : MajorityTreeEnsemble I A c) : Prop :=
  ∀ T ∈ E.trees, T.IsReadOnce

/-- Definitional unfolding of `QueryComplexity.MajorityTreeEnsemble.IsReadOnce`. -/
lemma isReadOnce_def [DecidableEq I] {c : ℕ} (E : MajorityTreeEnsemble I A c) :
    E.IsReadOnce = ∀ T ∈ E.trees, T.IsReadOnce := by
  rfl

/-- An empty ensemble is vacuously read-once. -/
@[simp, grind =]
lemma isReadOnce_nil [DecidableEq I] {c : ℕ} :
    (⟨[]⟩ : MajorityTreeEnsemble I A c).IsReadOnce ↔ True := by
  simp [isReadOnce_def]

/-- Consing a tree onto an ensemble preserves read-once iff both head and tail are read-once. -/
@[simp, grind =]
lemma isReadOnce_cons [DecidableEq I] {c : ℕ} (T : DTree I A (Fin c))
    (Ts : List (DTree I A (Fin c))) :
    (⟨T :: Ts⟩ : MajorityTreeEnsemble I A c).IsReadOnce ↔
      T.IsReadOnce ∧ (⟨Ts⟩ : MajorityTreeEnsemble I A c).IsReadOnce := by
  simp [isReadOnce_def]

/-- Total edge count across all decision trees in the ensemble. -/
def size [Fintype A] {c : ℕ} (E : MajorityTreeEnsemble I A c) : ℕ :=
  (E.trees.map DTree.numEdges).sum

/-- Definitional unfolding of `QueryComplexity.MajorityTreeEnsemble.size`. -/
lemma size_def [Fintype A] {c : ℕ} (E : MajorityTreeEnsemble I A c) :
    E.size = (E.trees.map DTree.numEdges).sum := by
  rfl

/-- An empty ensemble has size `0`. -/
@[simp, grind =]
lemma size_nil [Fintype A] {c : ℕ} :
    (⟨[]⟩ : MajorityTreeEnsemble I A c).size = 0 := by
  rfl

/-- The size of a cons ensemble is the head tree's edge count plus the tail's size. -/
@[simp, grind =]
lemma size_cons [Fintype A] {c : ℕ} (T : DTree I A (Fin c)) (Ts : List (DTree I A (Fin c))) :
    (⟨T :: Ts⟩ : MajorityTreeEnsemble I A c).size =
      T.numEdges + (⟨Ts⟩ : MajorityTreeEnsemble I A c).size := by
  rfl

/-- A singleton majority-voting tree ensemble evaluates to the output of its sole tree. -/
theorem eval_singleton {c : ℕ} [NeZero c] (T : DTree I A (Fin c)) (x : I → A) :
    (⟨[T]⟩ : MajorityTreeEnsemble I A c).eval x = T.eval x := by
  rw [eval_def, argmaxFin_eq_iff]
  constructor
  · intro j
    simp only [voteCount_cons, voteCount_nil, add_zero, ↓reduceIte]
    split_ifs <;> omega
  · intro j hj
    simp only [voteCount_cons, voteCount_nil, add_zero, ↓reduceIte] at hj
    split_ifs at hj with heq
    · exact heq ▸ le_rfl

end MajorityTreeEnsemble

end MajorityEnsemble

/-! ### Rational-Weighted Decision Tree Ensembles -/

section WeightedEnsemble

/-- A finite ensemble of `c`-class deterministic decision trees with rational weights. -/
@[ext]
structure WeightedTreeEnsemble (I A : Type*) (c : ℕ) where
  /-- List of `(weight, tree)` pairs predicting classes in `Fin c`. -/
  trees : List (ℚ × DTree I A (Fin c))

namespace WeightedTreeEnsemble

/-- Total rational weight assigned to class `j` on input `x`. -/
def classWeight {c : ℕ} (E : WeightedTreeEnsemble I A c) (x : I → A) (j : Fin c) : ℚ :=
  (E.trees.map fun p ↦ if p.2.eval x = j then p.1 else 0).sum

/-- Definitional unfolding of `QueryComplexity.WeightedTreeEnsemble.classWeight`. -/
lemma classWeight_def {c : ℕ} (E : WeightedTreeEnsemble I A c) (x : I → A) (j : Fin c) :
    E.classWeight x j = (E.trees.map fun p ↦ if p.2.eval x = j then p.1 else 0).sum := by
  rfl

/-- An empty weighted ensemble assigns weight `0` to every class. -/
@[simp, grind =]
lemma classWeight_nil {c : ℕ} (x : I → A) (j : Fin c) :
    (⟨[]⟩ : WeightedTreeEnsemble I A c).classWeight x j = 0 := by
  rfl

/-- Prepending a weighted tree adds its weight to class `j` iff that tree outputs `j`. -/
@[simp, grind =]
lemma classWeight_cons {c : ℕ} (w : ℚ) (T : DTree I A (Fin c))
    (Ts : List (ℚ × DTree I A (Fin c))) (x : I → A) (j : Fin c) :
    (⟨(w, T) :: Ts⟩ : WeightedTreeEnsemble I A c).classWeight x j =
      (if T.eval x = j then w else 0) +
        (⟨Ts⟩ : WeightedTreeEnsemble I A c).classWeight x j := by
  rfl

/-- Class predicted by a weighted tree ensemble `E` on input `x`, breaking ties by smallest class
index. -/
def eval {c : ℕ} [NeZero c] (E : WeightedTreeEnsemble I A c) (x : I → A) : Fin c :=
  argmaxFin (E.classWeight x)

/-- Definitional unfolding of `QueryComplexity.WeightedTreeEnsemble.eval`. -/
lemma eval_def {c : ℕ} [NeZero c] (E : WeightedTreeEnsemble I A c) (x : I → A) :
    E.eval x = argmaxFin (E.classWeight x) := by
  rfl

/-- Predicate stating that every decision tree in a weighted ensemble is read-once. -/
def IsReadOnce [DecidableEq I] {c : ℕ} (E : WeightedTreeEnsemble I A c) : Prop :=
  ∀ p ∈ E.trees, p.2.IsReadOnce

/-- Definitional unfolding of `QueryComplexity.WeightedTreeEnsemble.IsReadOnce`. -/
lemma isReadOnce_def [DecidableEq I] {c : ℕ} (E : WeightedTreeEnsemble I A c) :
    E.IsReadOnce = ∀ p ∈ E.trees, p.2.IsReadOnce := by
  rfl

/-- An empty weighted ensemble is vacuously read-once. -/
@[simp, grind =]
lemma isReadOnce_nil [DecidableEq I] {c : ℕ} :
    (⟨[]⟩ : WeightedTreeEnsemble I A c).IsReadOnce ↔ True := by
  simp [isReadOnce_def]

/-- Consing a weighted tree preserves read-once iff both head tree and tail are read-once. -/
@[simp, grind =]
lemma isReadOnce_cons [DecidableEq I] {c : ℕ} (p : ℚ × DTree I A (Fin c))
    (ps : List (ℚ × DTree I A (Fin c))) :
    (⟨p :: ps⟩ : WeightedTreeEnsemble I A c).IsReadOnce ↔
      p.2.IsReadOnce ∧ (⟨ps⟩ : WeightedTreeEnsemble I A c).IsReadOnce := by
  simp [isReadOnce_def]

/-- Total edge count across all decision trees in a weighted ensemble. -/
def size [Fintype A] {c : ℕ} (E : WeightedTreeEnsemble I A c) : ℕ :=
  (E.trees.map fun p ↦ p.2.numEdges).sum

/-- Definitional unfolding of `QueryComplexity.WeightedTreeEnsemble.size`. -/
lemma size_def [Fintype A] {c : ℕ} (E : WeightedTreeEnsemble I A c) :
    E.size = (E.trees.map fun p ↦ p.2.numEdges).sum := by
  rfl

/-- An empty weighted ensemble has size `0`. -/
@[simp, grind =]
lemma size_nil [Fintype A] {c : ℕ} :
    (⟨[]⟩ : WeightedTreeEnsemble I A c).size = 0 := by
  rfl

/-- The size of a cons weighted ensemble is the head tree's edge count plus the tail's size. -/
@[simp, grind =]
lemma size_cons [Fintype A] {c : ℕ} (p : ℚ × DTree I A (Fin c))
    (ps : List (ℚ × DTree I A (Fin c))) :
    (⟨p :: ps⟩ : WeightedTreeEnsemble I A c).size =
      p.2.numEdges + (⟨ps⟩ : WeightedTreeEnsemble I A c).size := by
  rfl

end WeightedTreeEnsemble

/-- Embeds a majority-voting ensemble as a weighted ensemble by assigning unit weight `1 : ℚ` to
every constituent tree. -/
def MajorityTreeEnsemble.toWeighted {c : ℕ} (E : MajorityTreeEnsemble I A c) :
    WeightedTreeEnsemble I A c :=
  ⟨E.trees.map fun T ↦ (1, T)⟩

/-- Definitional unfolding of `QueryComplexity.MajorityTreeEnsemble.toWeighted`. -/
lemma MajorityTreeEnsemble.toWeighted_def {c : ℕ} (E : MajorityTreeEnsemble I A c) :
    E.toWeighted = ⟨E.trees.map fun T ↦ (1, T)⟩ := by
  rfl

/-- The underlying tree list of `E.toWeighted` pairs each tree of `E` with weight `1`. -/
@[simp, grind =]
lemma MajorityTreeEnsemble.trees_toWeighted {c : ℕ} (E : MajorityTreeEnsemble I A c) :
    E.toWeighted.trees = E.trees.map fun T ↦ (1, T) := by
  rfl

/-- The unit-weight embedding preserves read-once status. -/
@[simp, grind =]
lemma MajorityTreeEnsemble.isReadOnce_toWeighted [DecidableEq I] {c : ℕ}
    (E : MajorityTreeEnsemble I A c) :
    E.toWeighted.IsReadOnce ↔ E.IsReadOnce := by
  simp [WeightedTreeEnsemble.isReadOnce_def, MajorityTreeEnsemble.isReadOnce_def]

/-- The unit-weight embedding preserves total edge count. -/
@[simp, grind =]
lemma MajorityTreeEnsemble.size_toWeighted [Fintype A] {c : ℕ}
    (E : MajorityTreeEnsemble I A c) :
    E.toWeighted.size = E.size := by
  simp [WeightedTreeEnsemble.size_def, MajorityTreeEnsemble.size_def, Function.comp_def]

/-- The class weight of `E.toWeighted` equals the rational cast of `E.voteCount`. -/
theorem MajorityTreeEnsemble.classWeight_toWeighted {c : ℕ} (E : MajorityTreeEnsemble I A c)
    (x : I → A) (j : Fin c) :
    E.toWeighted.classWeight x j = (E.voteCount x j : ℚ) := by
  rcases E with ⟨Ts⟩
  induction Ts with
  | nil =>
    simp [toWeighted_def]
  | cons T rest ih =>
    simp only [toWeighted_def, List.map_cons] at ih ⊢
    rw [WeightedTreeEnsemble.classWeight_cons, MajorityTreeEnsemble.voteCount_cons, Nat.cast_add]
    rw [ih]
    split_ifs <;> simp

/-- The unit-weight embedding `E.toWeighted` computes the exact same class prediction as `E`. -/
theorem MajorityTreeEnsemble.eval_toWeighted {c : ℕ} [NeZero c] (E : MajorityTreeEnsemble I A c)
    (x : I → A) :
    E.toWeighted.eval x = E.eval x := by
  rw [WeightedTreeEnsemble.eval_def, MajorityTreeEnsemble.eval_def]
  have hfun : E.toWeighted.classWeight x = fun j ↦ (E.voteCount x j : ℚ) :=
    funext fun j ↦ E.classWeight_toWeighted x j
  rw [hfun]
  exact argmaxFin_comp_strictMono Nat.strictMono_cast (E.voteCount x)

end WeightedEnsemble

/-! ### Concrete Non-Vacuity Witness: 3-Bit Majority Ensemble -/

section Witness

/-- Single-query decision tree on `Fin 3 → Bool` returning `1 : Fin 2` if bit `i` is `true` and
`0 : Fin 2` otherwise. -/
def bitTree (i : Fin 3) : DTree (Fin 3) Bool (Fin 2) :=
  DTree.node i fun b ↦ DTree.leaf (if b then 1 else 0)

/-- Definitional unfolding of `QueryComplexity.bitTree`. -/
lemma bitTree_def (i : Fin 3) :
    bitTree i = DTree.node i fun b ↦ DTree.leaf (if b then 1 else 0) := by
  rfl

/-- Evaluating `bitTree i` on `x` returns `1` when `x i = true` and `0` otherwise. -/
@[simp, grind =]
lemma eval_bitTree (i : Fin 3) (x : Fin 3 → Bool) :
    (bitTree i).eval x = if x i then 1 else 0 := by
  rfl

/-- A 3-tree read-once majority ensemble on `Fin 3 → Bool` computing the 3-bit majority function. -/
def maj3Ensemble : MajorityTreeEnsemble (Fin 3) Bool 2 :=
  ⟨[bitTree 0, bitTree 1, bitTree 2]⟩

/-- Definitional unfolding of `QueryComplexity.maj3Ensemble`. -/
lemma maj3Ensemble_def :
    maj3Ensemble = ⟨[bitTree 0, bitTree 1, bitTree 2]⟩ := by
  rfl

/-- The 3-bit majority ensemble is read-once. -/
theorem maj3Ensemble_isReadOnce : maj3Ensemble.IsReadOnce := by
  rw [maj3Ensemble_def]
  simp only [MajorityTreeEnsemble.isReadOnce_cons, MajorityTreeEnsemble.isReadOnce_nil, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bitTree_def, DTree.isReadOnce_def]

/-- The 3-bit majority ensemble has `6` total edges. -/
theorem maj3Ensemble_size : maj3Ensemble.size = 6 := by
  rw [maj3Ensemble_def]
  simp [bitTree_def]

/-- On every 3-bit input `x : Fin 3 → Bool`, `maj3Ensemble` computes the 3-bit majority. -/
theorem maj3Ensemble_eval_eq (x : Fin 3 → Bool) :
    maj3Ensemble.eval x =
      if (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) then 1 else 0 := by
  rw [maj3Ensemble_def, MajorityTreeEnsemble.eval_def, argmaxFin_def]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [MajorityTreeEnsemble.voteCount_cons, MajorityTreeEnsemble.voteCount_nil,
      h0, h1, h2, List.finRange_succ]

end Witness

end QueryComplexity
