module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import PaperLib.Computability.ContextFree.Basic
public import PaperLib.Computability.Automata.TreeAutomata.RankedTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-!
# Weighted and Probabilistic Context-Free Grammars, Skeletal Projections, and Tree Series

Structural predicates and weighted/probabilistic semantics for context-free grammars on top of
`Mathlib.Computability.ContextFreeGrammar`, `PaperLib.Computability.ContextFree.Basic`, and
`PaperLib.Computability.Automata.TreeAutomata.RankedTree`, proved entirely under standard Lean
axioms.

## Main definitions

- `ContextFreeGrammar.IsEpsFree`, `ContextFreeGrammar.IsInvertible`: epsilon-freeness and
  invertibility predicates on context-free grammars.
- `ContextFreeGrammar.ParseTree.skeleton`, `ContextFreeGrammar.Forest.skeletonList`: skeletal
  projection of parse trees and parse forests of an epsilon-free grammar into
  `PaperLib.TreeAutomata.SkeletalTree`.
- `ContextFreeGrammar.IsStructurallyUnambiguous`,
  `ContextFreeGrammar.IsStronglyStructurallyUnambiguous`: structural and strong structural
  unambiguity via injectivity of the skeletal projection.
- `ContextFreeGrammar.Weighted`: weighted context-free grammars assigning a weight in `R` to each
  production rule.
- `ContextFreeGrammar.ParseTree.ruleCount`, `ContextFreeGrammar.Forest.ruleCount`,
  `ContextFreeGrammar.ParseTree.weight`, `ContextFreeGrammar.Forest.weight`: rule multiplicities
  and multiplicative parse-tree weights.
- `ContextFreeGrammar.Weighted.IsNonneg`, `ContextFreeGrammar.Weighted.IsProbabilistic`:
  nonnegative weighted grammars and probabilistic context-free grammars (PCFGs).
- `ContextFreeGrammar.Weighted.skeletonWeightAt`, `ContextFreeGrammar.Weighted.skeletalSeries`,
  `ContextFreeGrammar.Weighted.wordWeight`, `ContextFreeGrammar.Weighted.IsConvergent`:
  recursive skeletal tree weights, formal skeletal tree series, word weights, and convergence.
- `ContextFreeGrammar.sampleBinaryPCFG`: concrete non-degenerate binary PCFG witness over `Bool`
  and `ℝ`.

## Main results

- `ContextFreeGrammar.IsEpsFree.nil_notMem_language`: epsilon-free grammars do not derive the
  empty word.
- `ContextFreeGrammar.ParseTree.yield_skeleton`: skeletal projection preserves terminal yields.
- `ContextFreeGrammar.ParseTree.weight_eq_prod_pow`: multiplicative tree weight factorization
  `t.weight W = ∏ r ∈ W.grammar.rules, W.weight r ^ t.ruleCount r`.
- `ContextFreeGrammar.Weighted.skeletonWeightAt_nonneg`: nonnegativity of recursive skeletal
  weights for nonnegative weighted grammars.
- `ContextFreeGrammar.Weighted.wordWeight_eq_zero_of_notMem_language`: words outside the grammar
  language have zero total weight.
-/

public section

namespace ContextFreeGrammar

open PaperLib

universe u v

variable {T : Type u}

/-! ### Structural Predicates and Skeletal Projections -/

section Structural

/-- A context-free grammar is epsilon-free if every production rule has a nonempty right-hand
side. -/
def IsEpsFree (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, r.output ≠ []

/-- Unfolding lemma for `ContextFreeGrammar.IsEpsFree`. -/
theorem isEpsFree_def (g : ContextFreeGrammar T) :
    g.IsEpsFree = ∀ r ∈ g.rules, r.output ≠ [] := by rfl

/-- Characterization of `ContextFreeGrammar.IsEpsFree`. -/
theorem isEpsFree_iff (g : ContextFreeGrammar T) :
    g.IsEpsFree ↔ ∀ r ∈ g.rules, r.output ≠ [] := Iff.rfl

/-- Every production rule of an epsilon-free grammar has strictly positive output length. -/
theorem IsEpsFree.output_length_pos {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) : 0 < r.output.length :=
  List.length_pos_of_ne_nil (hg r hr)

/-- An epsilon-free grammar cannot derive the empty word from any nonterminal. -/
theorem IsEpsFree.nil_notMem_languageAt {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    (A : g.NT) : [] ∉ g.languageAt A := by
  intro hmem
  rw [mem_languageAt_iff, List.map_nil] at hmem
  rcases hmem.eq_or_tail with heq | ⟨_, _, r, hr, hrew⟩
  · exact List.cons_ne_nil _ _ heq.symm
  · obtain ⟨p, q, _, hpq⟩ := hrew.exists_parts
    have hlen := congrArg List.length hpq
    simp only [List.length_nil, List.length_append] at hlen
    exact hg r hr (List.length_eq_zero_iff.mp (by omega))

/-- An epsilon-free grammar does not contain the empty word in its language. -/
theorem IsEpsFree.nil_notMem_language {g : ContextFreeGrammar T} (hg : g.IsEpsFree) :
    [] ∉ g.language :=
  hg.nil_notMem_languageAt g.initial

/-- Every grammar in strict Chomsky normal form is epsilon-free. -/
theorem IsCNF.isEpsFree {g : ContextFreeGrammar T} (h : g.IsCNF) : g.IsEpsFree := by
  intro r hr hnil
  rcases h r hr with ⟨a, ha⟩ | ⟨B, C, hBC⟩ <;> simp [hnil] at *

/-- A context-free grammar is invertible if every rule right-hand side determines its input
nonterminal uniquely among rules of the grammar. -/
def IsInvertible (g : ContextFreeGrammar T) : Prop :=
  ∀ r₁ ∈ g.rules, ∀ r₂ ∈ g.rules, r₁.output = r₂.output → r₁.input = r₂.input

/-- Unfolding lemma for `ContextFreeGrammar.IsInvertible`. -/
theorem isInvertible_def (g : ContextFreeGrammar T) :
    g.IsInvertible =
      ∀ r₁ ∈ g.rules, ∀ r₂ ∈ g.rules, r₁.output = r₂.output → r₁.input = r₂.input := by rfl

/-- Characterization of `ContextFreeGrammar.IsInvertible`. -/
theorem isInvertible_iff (g : ContextFreeGrammar T) :
    g.IsInvertible ↔
      ∀ r₁ ∈ g.rules, ∀ r₂ ∈ g.rules, r₁.output = r₂.output → r₁.input = r₂.input := Iff.rfl

/-- In an invertible grammar, two rules with the same right-hand side are equal. -/
theorem IsInvertible.eq_of_output_eq {g : ContextFreeGrammar T} (hg : g.IsInvertible)
    {r₁ r₂ : ContextFreeRule T g.NT} (hr₁ : r₁ ∈ g.rules) (hr₂ : r₂ ∈ g.rules)
    (hout : r₁.output = r₂.output) : r₁ = r₂ := by
  cases r₁
  cases r₂
  simp only [ContextFreeRule.mk.injEq]
  exact ⟨hg _ hr₁ _ hr₂ hout, hout⟩

mutual
/-- Skeletal projection of a parse tree in an epsilon-free grammar into a
`PaperLib.TreeAutomata.SkeletalTree T`, erasing nonterminal rule labels while preserving branching
arities and terminal leaves. -/
def ParseTree.skeleton {g : ContextFreeGrammar T} (hg : g.IsEpsFree) :
    ∀ {X : Symbol T g.NT} {w : List T}, g.ParseTree X w → TreeAutomata.SkeletalTree T
  | _, _, .leaf a => TreeAutomata.SkeletalTree.leaf a
  | _, _, .node r hr f =>
      let p := f.skeletonSubtype hg
      TreeAutomata.SkeletalTree.internal (k := r.output.length - 1)
        (fun i => p.1.get (i.cast (by
          rw [p.2]
          exact Nat.sub_add_cancel (hg.output_length_pos hr))))

private def Forest.skeletonSubtype {g : ContextFreeGrammar T} (hg : g.IsEpsFree) :
    ∀ {s : List (Symbol T g.NT)} {w : List T},
      g.Forest s w → { l : List (TreeAutomata.SkeletalTree T) // l.length = s.length }
  | _, _, .nil => ⟨[], rfl⟩
  | _, _, .cons t f =>
      let p := f.skeletonSubtype hg
      ⟨t.skeleton hg :: p.1, congrArg Nat.succ p.2⟩
end

/-- List of skeletal projections of the trees in a parse forest `f` of an epsilon-free grammar. -/
def Forest.skeletonList {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {s : List (Symbol T g.NT)} {w : List T} (f : g.Forest s w) :
    List (TreeAutomata.SkeletalTree T) :=
  (f.skeletonSubtype hg).1

/-- Skeletal projection of a terminal leaf parse tree is the corresponding skeletal leaf. -/
@[simp] theorem ParseTree.skeleton_leaf {g : ContextFreeGrammar T} (hg : g.IsEpsFree) (a : T) :
    (ParseTree.leaf (g := g) a).skeleton hg = TreeAutomata.SkeletalTree.leaf a := by rfl

/-- Skeletal projection list of the empty parse forest is empty. -/
@[simp] theorem Forest.skeletonList_nil {g : ContextFreeGrammar T} (hg : g.IsEpsFree) :
    (Forest.nil (g := g)).skeletonList hg = [] := by rfl

/-- Skeletal projection list of a cons parse forest prepends the head tree's skeleton. -/
@[simp] theorem Forest.skeletonList_cons {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {X : Symbol T g.NT} {xs : List (Symbol T g.NT)} {w₁ w₂ : List T}
    (t : g.ParseTree X w₁) (f : g.Forest xs w₂) :
    (Forest.cons t f).skeletonList hg = t.skeleton hg :: f.skeletonList hg := by rfl

/-- The length of `f.skeletonList hg` equals the length of the sentential form `s`. -/
@[simp] theorem Forest.length_skeletonList {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {s : List (Symbol T g.NT)} {w : List T} (f : g.Forest s w) :
    (f.skeletonList hg).length = s.length :=
  (f.skeletonSubtype hg).2

/-- Unfolding of `ParseTree.skeleton` at a rule expansion node whose right-hand side has length
`k + 1`. -/
theorem ParseTree.skeleton_node {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {w : List T}
    (f : g.Forest r.output w) {k : ℕ} (hk : r.output.length = k + 1) :
    (ParseTree.node r hr f).skeleton hg =
      TreeAutomata.SkeletalTree.internal (k := k)
        (fun i => (f.skeletonList hg).get
          (i.cast ((Forest.length_skeletonList hg f).trans hk).symm)) := by
  change TreeAutomata.SkeletalTree.internal (k := r.output.length - 1)
      (fun i => (f.skeletonList hg).get (i.cast _)) =
    TreeAutomata.SkeletalTree.internal (k := k)
      (fun i => (f.skeletonList hg).get (i.cast _))
  have hk' : r.output.length - 1 = k := by omega
  cases hk'
  congr 1

private lemma list_ofFn_get_cast_map {α β : Type*} (l : List α) (f : α → β) {n : ℕ}
    (hn : l.length = n) :
    List.ofFn (fun i : Fin n => f (l.get (i.cast hn.symm))) = l.map f := by
  subst hn
  change List.ofFn (f ∘ l.get) = l.map f
  rw [← List.map_ofFn, List.ofFn_get]

mutual
/-- Skeletal projection of a parse tree preserves its terminal yield. -/
theorem ParseTree.yield_skeleton {g : ContextFreeGrammar T} (hg : g.IsEpsFree) :
    ∀ {X : Symbol T g.NT} {w : List T} (t : g.ParseTree X w),
      (t.skeleton hg).yield = w
  | _, _, .leaf a => by simp
  | _, _, .node r hr f => by
      have hpos : 0 < r.output.length := hg.output_length_pos hr
      have hk : r.output.length = (r.output.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rw [ParseTree.skeleton_node hg hr f hk, TreeAutomata.SkeletalTree.yield_internal]
      rw [list_ofFn_get_cast_map (f.skeletonList hg) TreeAutomata.SkeletalTree.yield
        ((Forest.length_skeletonList hg f).trans hk)]
      exact Forest.yield_skeletonList hg f

/-- Concatenating the yields of the skeletal trees in `f.skeletonList hg` recovers the forest
yield `w`. -/
theorem Forest.yield_skeletonList {g : ContextFreeGrammar T} (hg : g.IsEpsFree) :
    ∀ {s : List (Symbol T g.NT)} {w : List T} (f : g.Forest s w),
      ((f.skeletonList hg).map TreeAutomata.SkeletalTree.yield).flatten = w
  | _, _, .nil => by simp
  | _, _, .cons t f => by
      simp [ParseTree.yield_skeleton hg t, Forest.yield_skeletonList hg f]
end

/-- An epsilon-free grammar is structurally unambiguous if every skeletal tree is the skeletal
projection of at most one parse tree rooted at `g.initial`. -/
def IsStructurallyUnambiguous (g : ContextFreeGrammar T) (hg : g.IsEpsFree) : Prop :=
  ∀ {w : List T} (t₁ t₂ : g.ParseTree (.nonterminal g.initial) w),
    t₁.skeleton hg = t₂.skeleton hg → t₁ = t₂

/-- Unfolding lemma for `ContextFreeGrammar.IsStructurallyUnambiguous`. -/
theorem isStructurallyUnambiguous_def (g : ContextFreeGrammar T) (hg : g.IsEpsFree) :
    g.IsStructurallyUnambiguous hg =
      ∀ {w : List T} (t₁ t₂ : g.ParseTree (.nonterminal g.initial) w),
        t₁.skeleton hg = t₂.skeleton hg → t₁ = t₂ := by rfl

/-- Characterization of `ContextFreeGrammar.IsStructurallyUnambiguous`. -/
theorem isStructurallyUnambiguous_iff (g : ContextFreeGrammar T) (hg : g.IsEpsFree) :
    g.IsStructurallyUnambiguous hg ↔
      ∀ {w : List T} (t₁ t₂ : g.ParseTree (.nonterminal g.initial) w),
        t₁.skeleton hg = t₂.skeleton hg → t₁ = t₂ := Iff.rfl

/-- An epsilon-free grammar is strongly structurally unambiguous if every skeletal tree uniquely
determines both the root symbol and the parse tree. -/
def IsStronglyStructurallyUnambiguous (g : ContextFreeGrammar T) (hg : g.IsEpsFree) : Prop :=
  ∀ {X₁ X₂ : Symbol T g.NT} {w : List T} (t₁ : g.ParseTree X₁ w) (t₂ : g.ParseTree X₂ w),
    t₁.skeleton hg = t₂.skeleton hg → X₁ = X₂ ∧ HEq t₁ t₂

/-- Unfolding lemma for `ContextFreeGrammar.IsStronglyStructurallyUnambiguous`. -/
theorem isStronglyStructurallyUnambiguous_def (g : ContextFreeGrammar T) (hg : g.IsEpsFree) :
    g.IsStronglyStructurallyUnambiguous hg =
      ∀ {X₁ X₂ : Symbol T g.NT} {w : List T} (t₁ : g.ParseTree X₁ w) (t₂ : g.ParseTree X₂ w),
        t₁.skeleton hg = t₂.skeleton hg → X₁ = X₂ ∧ HEq t₁ t₂ := by rfl

/-- Characterization of `ContextFreeGrammar.IsStronglyStructurallyUnambiguous`. -/
theorem isStronglyStructurallyUnambiguous_iff (g : ContextFreeGrammar T) (hg : g.IsEpsFree) :
    g.IsStronglyStructurallyUnambiguous hg ↔
      ∀ {X₁ X₂ : Symbol T g.NT} {w : List T} (t₁ : g.ParseTree X₁ w) (t₂ : g.ParseTree X₂ w),
        t₁.skeleton hg = t₂.skeleton hg → X₁ = X₂ ∧ HEq t₁ t₂ := Iff.rfl

/-- Every strongly structurally unambiguous grammar is structurally unambiguous. -/
theorem IsStronglyStructurallyUnambiguous.isStructurallyUnambiguous
    {g : ContextFreeGrammar T} {hg : g.IsEpsFree}
    (h : g.IsStronglyStructurallyUnambiguous hg) : g.IsStructurallyUnambiguous hg := by
  intro w t₁ t₂ hs
  exact eq_of_heq (h t₁ t₂ hs).2

end Structural

/-! ### Weighted and Probabilistic Context-Free Grammars -/

section WeightedCFG

/-- A weighted context-free grammar over terminal alphabet `T` and weight type `R`, consisting of
an underlying context-free grammar together with a rule-weight assignment. -/
structure Weighted (T : Type u) (R : Type v) where
  /-- The underlying unweighted context-free grammar. -/
  grammar : ContextFreeGrammar T
  /-- Weight assigned to each production rule. -/
  weight : ContextFreeRule T grammar.NT → R

mutual
/-- Number of occurrences of production rule `r` in a parse tree `t`. -/
noncomputable def ParseTree.ruleCount {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) :
    ∀ {X : Symbol T g.NT} {w : List T}, g.ParseTree X w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node r' _ f => by
      classical
      exact (if r' = r then 1 else 0) + f.ruleCount r

/-- Number of occurrences of production rule `r` across all trees in a parse forest `f`. -/
noncomputable def Forest.ruleCount {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) :
    ∀ {s : List (Symbol T g.NT)} {w : List T}, g.Forest s w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t f => t.ruleCount r + f.ruleCount r
end

/-- A terminal leaf parse tree uses every rule zero times. -/
@[simp] theorem ParseTree.ruleCount_leaf {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) (a : T) :
    (ParseTree.leaf (g := g) a).ruleCount r = 0 := by rfl

/-- Rule multiplicity at a node adds `1` for the applied rule to the child forest count. -/
@[simp] theorem ParseTree.ruleCount_node {g : ContextFreeGrammar T}
    (r r' : ContextFreeRule T g.NT) (hr' : r' ∈ g.rules) {w : List T}
    (f : g.Forest r'.output w) :
    (ParseTree.node r' hr' f).ruleCount r =
      (by classical exact if r' = r then 1 else 0) + f.ruleCount r := by rfl

/-- The empty parse forest uses every rule zero times. -/
@[simp] theorem Forest.ruleCount_nil {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) :
    (Forest.nil (g := g)).ruleCount r = 0 := by rfl

/-- Rule multiplicity of a cons forest is the sum of head and tail multiplicities. -/
@[simp] theorem Forest.ruleCount_cons {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) {X : Symbol T g.NT}
    {xs : List (Symbol T g.NT)} {w₁ w₂ : List T} (t : g.ParseTree X w₁) (f : g.Forest xs w₂) :
    (Forest.cons t f).ruleCount r = t.ruleCount r + f.ruleCount r := by rfl

mutual
/-- Multiplicative weight of a parse tree under a weighted context-free grammar `W`. -/
def ParseTree.weight {R : Type v} [CommSemiring R] (W : Weighted T R) :
    ∀ {X : Symbol T W.grammar.NT} {w : List T}, W.grammar.ParseTree X w → R
  | _, _, .leaf _ => 1
  | _, _, .node r _ f => W.weight r * f.weight W

/-- Multiplicative weight of a parse forest under a weighted context-free grammar `W`. -/
def Forest.weight {R : Type v} [CommSemiring R] (W : Weighted T R) :
    ∀ {s : List (Symbol T W.grammar.NT)} {w : List T}, W.grammar.Forest s w → R
  | _, _, .nil => 1
  | _, _, .cons t f => t.weight W * f.weight W
end

/-- A terminal leaf parse tree has weight `1`. -/
@[simp] theorem ParseTree.weight_leaf {R : Type v} [CommSemiring R] (W : Weighted T R) (a : T) :
    (ParseTree.leaf (g := W.grammar) a).weight W = 1 := by rfl

/-- Weight of a rule node parse tree is the rule weight times the child forest weight. -/
@[simp] theorem ParseTree.weight_node {R : Type v} [CommSemiring R] (W : Weighted T R)
    (r : ContextFreeRule T W.grammar.NT) (hr : r ∈ W.grammar.rules) {w : List T}
    (f : W.grammar.Forest r.output w) :
    (ParseTree.node r hr f).weight W = W.weight r * f.weight W := by rfl

/-- The empty parse forest has weight `1`. -/
@[simp] theorem Forest.weight_nil {R : Type v} [CommSemiring R] (W : Weighted T R) :
    (Forest.nil (g := W.grammar)).weight W = 1 := by rfl

/-- Weight of a cons forest is the product of head tree weight and tail forest weight. -/
@[simp] theorem Forest.weight_cons {R : Type v} [CommSemiring R] (W : Weighted T R)
    {X : Symbol T W.grammar.NT} {xs : List (Symbol T W.grammar.NT)} {w₁ w₂ : List T}
    (t : W.grammar.ParseTree X w₁) (f : W.grammar.Forest xs w₂) :
    (Forest.cons t f).weight W = t.weight W * f.weight W := by rfl

mutual
/-- Multiplicative factorization of a parse tree's weight as the product over all grammar rules
of rule weights raised to their occurrence counts. -/
theorem ParseTree.weight_eq_prod_pow {R : Type v} [CommSemiring R] (W : Weighted T R) :
    ∀ {X : Symbol T W.grammar.NT} {w : List T} (t : W.grammar.ParseTree X w),
      t.weight W = ∏ r ∈ W.grammar.rules, W.weight r ^ t.ruleCount r
  | _, _, .leaf _ => by simp
  | _, _, .node r₀ hr₀ f => by
      classical
      rw [ParseTree.weight_node, Forest.weight_eq_prod_pow W f]
      have hsingle :
          W.weight r₀ =
            ∏ r ∈ W.grammar.rules, W.weight r ^ (if r₀ = r then 1 else 0) := by
        have hfun :
            (fun r => W.weight r ^ (if r₀ = r then 1 else 0)) =
              (fun r => if r₀ = r then W.weight r else 1) := by
          funext r
          split_ifs <;> simp
        rw [hfun, Finset.prod_ite_eq]
        exact (ite_eq_left_iff.mpr (fun h => (h hr₀).elim)).symm
      conv_lhs => rw [hsingle]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [← pow_add, ParseTree.ruleCount_node]

/-- Multiplicative factorization of a parse forest's weight as the product over all grammar rules
of rule weights raised to their occurrence counts. -/
theorem Forest.weight_eq_prod_pow {R : Type v} [CommSemiring R] (W : Weighted T R) :
    ∀ {s : List (Symbol T W.grammar.NT)} {w : List T} (f : W.grammar.Forest s w),
      f.weight W = ∏ r ∈ W.grammar.rules, W.weight r ^ f.ruleCount r
  | _, _, .nil => by simp
  | _, _, .cons t f => by
      rw [Forest.weight_cons, ParseTree.weight_eq_prod_pow W t, Forest.weight_eq_prod_pow W f,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [← pow_add, Forest.ruleCount_cons]
end

/-- A weighted grammar is nonnegative if every rule in `W.grammar.rules` has nonnegative weight. -/
def Weighted.IsNonneg {R : Type v} [LE R] [Zero R] (W : Weighted T R) : Prop :=
  ∀ r ∈ W.grammar.rules, 0 ≤ W.weight r

/-- Unfolding lemma for `ContextFreeGrammar.Weighted.IsNonneg`. -/
theorem Weighted.isNonneg_def {R : Type v} [LE R] [Zero R] (W : Weighted T R) :
    W.IsNonneg = ∀ r ∈ W.grammar.rules, 0 ≤ W.weight r := by rfl

/-- Characterization of `ContextFreeGrammar.Weighted.IsNonneg`. -/
theorem Weighted.isNonneg_iff {R : Type v} [LE R] [Zero R] (W : Weighted T R) :
    W.IsNonneg ↔ ∀ r ∈ W.grammar.rules, 0 ≤ W.weight r := Iff.rfl

mutual
/-- Every parse tree of a nonnegative weighted grammar has nonnegative weight. -/
theorem ParseTree.weight_nonneg {R : Type v} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {W : Weighted T R} (hW : W.IsNonneg) :
    ∀ {X : Symbol T W.grammar.NT} {w : List T} (t : W.grammar.ParseTree X w),
      0 ≤ t.weight W
  | _, _, .leaf _ => zero_le_one
  | _, _, .node r hr f => mul_nonneg (hW r hr) (Forest.weight_nonneg hW f)

/-- Every parse forest of a nonnegative weighted grammar has nonnegative weight. -/
theorem Forest.weight_nonneg {R : Type v} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {W : Weighted T R} (hW : W.IsNonneg) :
    ∀ {s : List (Symbol T W.grammar.NT)} {w : List T} (f : W.grammar.Forest s w),
      0 ≤ f.weight W
  | _, _, .nil => zero_le_one
  | _, _, .cons t f => mul_nonneg (ParseTree.weight_nonneg hW t) (Forest.weight_nonneg hW f)
end

/-- A weighted grammar is probabilistic (a PCFG) if every rule weight lies in `[0, 1]` and the
weights of rules expanding each nonterminal sum to `1`. -/
def Weighted.IsProbabilistic {R : Type v} [CommSemiring R] [PartialOrder R]
    (W : Weighted T R) : Prop :=
  let _ := Classical.decEq W.grammar.NT
  (∀ r ∈ W.grammar.rules, 0 ≤ W.weight r ∧ W.weight r ≤ 1) ∧
    ∀ V : W.grammar.NT, ∑ r ∈ W.grammar.rules with r.input = V, W.weight r = 1

/-- Unfolding lemma for `ContextFreeGrammar.Weighted.IsProbabilistic`. -/
theorem Weighted.isProbabilistic_def {R : Type v} [CommSemiring R] [PartialOrder R]
    (W : Weighted T R) :
    W.IsProbabilistic =
      (let _ := Classical.decEq W.grammar.NT
      (∀ r ∈ W.grammar.rules, 0 ≤ W.weight r ∧ W.weight r ≤ 1) ∧
        ∀ V : W.grammar.NT, ∑ r ∈ W.grammar.rules with r.input = V, W.weight r = 1) := by rfl

/-- Characterization of `ContextFreeGrammar.Weighted.IsProbabilistic` with any `DecidableEq`
instance on nonterminals. -/
theorem Weighted.isProbabilistic_iff {R : Type v} [CommSemiring R] [PartialOrder R]
    (W : Weighted T R) [DecidableEq W.grammar.NT] :
    W.IsProbabilistic ↔
      (∀ r ∈ W.grammar.rules, 0 ≤ W.weight r ∧ W.weight r ≤ 1) ∧
        ∀ V : W.grammar.NT, ∑ r ∈ W.grammar.rules with r.input = V, W.weight r = 1 := by
  rw [Weighted.isProbabilistic_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun V => ?_⟩
  · convert h2 V using 2
    ext r
    simp
  · convert h2 V using 2
    ext r
    simp

/-- Every probabilistic weighted grammar is nonnegative. -/
theorem Weighted.IsProbabilistic.isNonneg {R : Type v} [CommSemiring R] [PartialOrder R]
    {W : Weighted T R} (hW : W.IsProbabilistic) : W.IsNonneg :=
  fun r hr => (hW.1 r hr).1

end WeightedCFG

/-! ### Skeletal Tree Weights and Word Series -/

section TreeAndWordSeries

/-- Recursive skeletal tree weight `W.skeletonWeightAt X s`: the sum of weights of all parse
trees rooted at symbol `X` whose skeletal projection is `s`. -/
noncomputable def Weighted.skeletonWeightAt {R : Type v} [CommSemiring R]
    (W : Weighted T R) (X : Symbol T W.grammar.NT) (s : TreeAutomata.SkeletalTree T) : R :=
  TreeAutomata.RankedTree.rec (motive := fun _ => Symbol T W.grammar.NT → R)
    (fun {k} σ _ ih X => by
      classical
      exact match k, σ, ih with
      | 0, b, _ =>
          let b' : T := b
          match X with
          | .terminal a => if a = b' then 1 else 0
          | .nonterminal _ => 0
      | k + 1, _, ih =>
          match X with
          | .terminal _ => 0
          | .nonterminal V =>
              ∑ r ∈ W.grammar.rules with r.input = V,
                if h : r.output.length = k + 1 then
                  W.weight r * ∏ i : Fin (k + 1), ih i (r.output[i.1]'(by have := i.2; omega))
                else 0)
    s X

/-- At a skeletal leaf `b`, a terminal symbol `a` has weight `1` if `a = b` and `0` otherwise. -/
@[simp] theorem Weighted.skeletonWeightAt_terminal_leaf {R : Type v} [CommSemiring R]
    (W : Weighted T R) (a b : T) :
    W.skeletonWeightAt (.terminal a) (TreeAutomata.SkeletalTree.leaf b) =
      by classical exact if a = b then 1 else 0 := by rfl

/-- A nonterminal cannot match a bare skeletal leaf, so its weight there is `0`. -/
@[simp] theorem Weighted.skeletonWeightAt_nonterminal_leaf {R : Type v} [CommSemiring R]
    (W : Weighted T R) (V : W.grammar.NT) (b : T) :
    W.skeletonWeightAt (.nonterminal V) (TreeAutomata.SkeletalTree.leaf b) = 0 := by rfl

/-- A terminal cannot expand an internal skeletal node, so its weight there is `0`. -/
@[simp] theorem Weighted.skeletonWeightAt_terminal_internal {R : Type v} [CommSemiring R]
    (W : Weighted T R) (a : T) {k : ℕ}
    (children : Fin (k + 1) → TreeAutomata.SkeletalTree T) :
    W.skeletonWeightAt (.terminal a) (TreeAutomata.SkeletalTree.internal children) = 0 := by rfl

/-- Recursive sum formula for `Weighted.skeletonWeightAt` at a nonterminal and an internal
skeletal node of arity `k + 1`. -/
@[simp] theorem Weighted.skeletonWeightAt_nonterminal_internal {R : Type v} [CommSemiring R]
    (W : Weighted T R) (V : W.grammar.NT) {k : ℕ}
    (children : Fin (k + 1) → TreeAutomata.SkeletalTree T) :
    W.skeletonWeightAt (.nonterminal V) (TreeAutomata.SkeletalTree.internal children) =
      by
        classical
        exact ∑ r ∈ W.grammar.rules with r.input = V,
          if h : r.output.length = k + 1 then
            W.weight r *
              ∏ i : Fin (k + 1),
                W.skeletonWeightAt (r.output[i.1]'(by have := i.2; omega)) (children i)
          else 0 := by rfl

/-- Equivalent filtered-sum form of `Weighted.skeletonWeightAt_nonterminal_internal` over rules
with `r.input = V ∧ r.output.length = k + 1`. -/
theorem Weighted.skeletonWeightAt_nonterminal_internal_attach {R : Type v} [CommSemiring R]
    (W : Weighted T R) (V : W.grammar.NT) {k : ℕ}
    (children : Fin (k + 1) → TreeAutomata.SkeletalTree T) :
    W.skeletonWeightAt (.nonterminal V) (TreeAutomata.SkeletalTree.internal children) =
      by
        classical
        exact ∑ r ∈ (W.grammar.rules.filter
          (fun r => r.input = V ∧ r.output.length = k + 1)).attach,
          W.weight r.1 *
            ∏ i : Fin (k + 1),
              W.skeletonWeightAt
                (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
                (children i) := by
  classical
  rw [Weighted.skeletonWeightAt_nonterminal_internal]
  have hfilt :
      (W.grammar.rules.filter (fun r => r.input = V)).filter
          (fun r => r.output.length = k + 1) =
        W.grammar.rules.filter (fun r => r.input = V ∧ r.output.length = k + 1) := by
    ext r
    simp [and_assoc]
  rw [← Finset.sum_filter_add_sum_filter_not
    (W.grammar.rules.filter (fun r => r.input = V)) (fun r => r.output.length = k + 1)]
  have hzero :
      ∑ r ∈ (W.grammar.rules.filter (fun r => r.input = V)).filter
          (fun r => ¬ r.output.length = k + 1),
        (if h : r.output.length = k + 1 then
          W.weight r *
            ∏ i : Fin (k + 1),
              W.skeletonWeightAt (r.output[i.1]'(by have := i.2; omega)) (children i)
        else 0) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hne : ¬ r.output.length = k + 1 := (Finset.mem_filter.mp hr).2
    split_ifs
    rfl
  rw [hzero, add_zero, hfilt, ← Finset.sum_attach]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hlen : r.1.output.length = k + 1 := (Finset.mem_filter.mp r.2).2.2
  split_ifs
  rfl

/-- Formal skeletal tree series generated by a weighted grammar `W`. -/
noncomputable def Weighted.skeletalSeries {R : Type v} [CommSemiring R] (W : Weighted T R) :
    TreeAutomata.TreeSeries (TreeAutomata.SkeletalAlphabet T) R :=
  fun s => W.skeletonWeightAt (.nonterminal W.grammar.initial) s

/-- Unfolding lemma for `ContextFreeGrammar.Weighted.skeletalSeries`. -/
theorem Weighted.skeletalSeries_def {R : Type v} [CommSemiring R] (W : Weighted T R) :
    W.skeletalSeries = fun s => W.skeletonWeightAt (.nonterminal W.grammar.initial) s := by rfl

/-- Evaluation of `ContextFreeGrammar.Weighted.skeletalSeries` at a skeletal tree `s`. -/
@[simp] theorem Weighted.skeletalSeries_apply {R : Type v} [CommSemiring R] (W : Weighted T R)
    (s : TreeAutomata.SkeletalTree T) :
    W.skeletalSeries s = W.skeletonWeightAt (.nonterminal W.grammar.initial) s := by rfl

/-- Every skeletal tree weight is nonnegative for a nonnegative weighted grammar. -/
theorem Weighted.skeletonWeightAt_nonneg {R : Type v} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {W : Weighted T R}
    (hW : W.IsNonneg) (X : Symbol T W.grammar.NT) (s : TreeAutomata.SkeletalTree T) :
    0 ≤ W.skeletonWeightAt X s := by
  classical
  induction s generalizing X with
  | node σ children ih =>
    rename_i k
    cases k with
    | zero =>
      have hch : children = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst hch
      let b : T := σ
      change 0 ≤ W.skeletonWeightAt X (TreeAutomata.SkeletalTree.leaf b)
      cases X with
      | terminal a =>
        rw [Weighted.skeletonWeightAt_terminal_leaf]
        split_ifs
        · exact zero_le_one
        · exact le_refl 0
      | nonterminal V =>
        rw [Weighted.skeletonWeightAt_nonterminal_leaf]
    | succ k =>
      cases σ
      change 0 ≤ W.skeletonWeightAt X (TreeAutomata.SkeletalTree.internal children)
      cases X with
      | terminal a =>
        rw [Weighted.skeletonWeightAt_terminal_internal]
      | nonterminal V =>
        rw [Weighted.skeletonWeightAt_nonterminal_internal]
        refine Finset.sum_nonneg (fun r hr => ?_)
        split_ifs with hlen
        · exact mul_nonneg (hW r (Finset.mem_filter.mp hr).1)
            (Finset.prod_nonneg (fun i _ => ih i _))
        · exact le_refl 0

/-- The skeletal tree series of a nonnegative weighted grammar is pointwise nonnegative. -/
theorem Weighted.skeletalSeries_nonneg {R : Type v} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {W : Weighted T R}
    (hW : W.IsNonneg) (s : TreeAutomata.SkeletalTree T) :
    0 ≤ W.skeletalSeries s :=
  W.skeletonWeightAt_nonneg hW (.nonterminal W.grammar.initial) s

/-- Total weight assigned by `W` to a terminal word `w`, given by the sum of weights of all
parse trees rooted at `W.grammar.initial` with yield `w`. -/
noncomputable def Weighted.wordWeight {R : Type v} [CommSemiring R] [TopologicalSpace R]
    (W : Weighted T R) (w : List T) : R :=
  ∑' t : W.grammar.ParseTree (.nonterminal W.grammar.initial) w, t.weight W

/-- Unfolding lemma for `ContextFreeGrammar.Weighted.wordWeight`. -/
theorem Weighted.wordWeight_def {R : Type v} [CommSemiring R] [TopologicalSpace R]
    (W : Weighted T R) (w : List T) :
    W.wordWeight w =
      ∑' t : W.grammar.ParseTree (.nonterminal W.grammar.initial) w, t.weight W := by rfl

/-- Evaluation lemma for `ContextFreeGrammar.Weighted.wordWeight`. -/
@[simp] theorem Weighted.wordWeight_apply {R : Type v} [CommSemiring R] [TopologicalSpace R]
    (W : Weighted T R) (w : List T) :
    W.wordWeight w =
      ∑' t : W.grammar.ParseTree (.nonterminal W.grammar.initial) w, t.weight W := by rfl

/-- Any terminal word outside the grammar's language receives total weight `0`. -/
theorem Weighted.wordWeight_eq_zero_of_notMem_language {R : Type v} [CommSemiring R]
    [TopologicalSpace R] (W : Weighted T R) {w : List T} (hw : w ∉ W.grammar.language) :
    W.wordWeight w = 0 := by
  rw [Weighted.wordWeight_def]
  have hempty : IsEmpty (W.grammar.ParseTree (.nonterminal W.grammar.initial) w) := by
    refine ⟨fun t => hw ?_⟩
    rw [ContextFreeGrammar.mem_language_iff]
    exact t.derives
  exact tsum_empty

/-- A weighted grammar is convergent if the family of all parse-tree weights rooted at
`W.grammar.initial` is summable. -/
def Weighted.IsConvergent {R : Type v} [CommSemiring R] [TopologicalSpace R]
    (W : Weighted T R) : Prop :=
  Summable (fun p : Σ w : List T, W.grammar.ParseTree (.nonterminal W.grammar.initial) w =>
    p.2.weight W)

/-- Unfolding lemma for `ContextFreeGrammar.Weighted.IsConvergent`. -/
theorem Weighted.isConvergent_def {R : Type v} [CommSemiring R] [TopologicalSpace R]
    (W : Weighted T R) :
    W.IsConvergent =
      Summable (fun p : Σ w : List T, W.grammar.ParseTree (.nonterminal W.grammar.initial) w =>
        p.2.weight W) := by rfl

/-- Characterization of `ContextFreeGrammar.Weighted.IsConvergent`. -/
theorem Weighted.isConvergent_iff {R : Type v} [CommSemiring R] [TopologicalSpace R]
    (W : Weighted T R) :
    W.IsConvergent ↔
      Summable (fun p : Σ w : List T, W.grammar.ParseTree (.nonterminal W.grammar.initial) w =>
        p.2.weight W) := Iff.rfl

/-- If a weighted grammar over a complete uniform commutative ring is convergent, then for every
terminal word `w`, the family of weights of parse trees deriving `w` is summable. -/
theorem Weighted.IsConvergent.summable_word {R : Type v} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] {W : Weighted T R} (hW : W.IsConvergent)
    (w : List T) :
    Summable (fun t : W.grammar.ParseTree (.nonterminal W.grammar.initial) w => t.weight W) := by
  refine Summable.comp_injective hW (i := fun t => ⟨w, t⟩) ?_
  intro t₁ t₂ h
  cases h
  rfl

/-- Parse trees of an epsilon-free grammar `g` rooted at `X` whose skeletal projection is `s`. -/
abbrev ParseTreeWithSkeleton (g : ContextFreeGrammar T) (hg : g.IsEpsFree)
    (X : Symbol T g.NT) (s : TreeAutomata.SkeletalTree T) : Type u :=
  Σ w : List T, { t : g.ParseTree X w // t.skeleton hg = s }

private def ForestWithSkeleton (g : ContextFreeGrammar T) (hg : g.IsEpsFree)
    (symbs : List (Symbol T g.NT)) {n : ℕ} (hn : symbs.length = n)
    (skels : Fin n → TreeAutomata.SkeletalTree T) : Type u :=
  Σ w : List T,
    { f : g.Forest symbs w //
      ∀ i : Fin n, (f.skeletonList hg).get (i.cast ((f.length_skeletonList hg).trans hn).symm) =
        skels i }

private def forestWithSkeletonNilEquiv (g : ContextFreeGrammar T) (hg : g.IsEpsFree)
    (skels : Fin 0 → TreeAutomata.SkeletalTree T) :
    ForestWithSkeleton g hg [] rfl skels ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨[], ⟨.nil, fun i => i.elim0⟩⟩
  left_inv p := by
    rcases p with ⟨w, ⟨f, hf⟩⟩
    cases f
    rfl
  right_inv _ := rfl

private def forestWithSkeletonConsEquiv (g : ContextFreeGrammar T) (hg : g.IsEpsFree)
    (X : Symbol T g.NT) (xs : List (Symbol T g.NT)) {n : ℕ} (hn : xs.length + 1 = n + 1)
    (skels : Fin (n + 1) → TreeAutomata.SkeletalTree T) :
    ForestWithSkeleton g hg (X :: xs) hn skels ≃
      ParseTreeWithSkeleton g hg X (skels 0) ×
        ForestWithSkeleton g hg xs (Nat.succ.inj hn) (fun i => skels i.succ) where
  toFun p :=
    match p with
    | ⟨_, ⟨.cons t f, hf⟩⟩ =>
      (⟨_, ⟨t, by simpa using hf 0⟩⟩,
       ⟨_, ⟨f, fun i => by simpa using hf i.succ⟩⟩)
  invFun q :=
    ⟨q.1.1 ++ q.2.1, ⟨.cons q.1.2.1 q.2.2.1, fun i => by
      refine Fin.cases ?_ ?_ i
      · simpa using q.1.2.2
      · intro j
        simpa using q.2.2.2 j⟩⟩
  left_inv p := by
    rcases p with ⟨w, ⟨f, hf⟩⟩
    cases f
    rfl
  right_inv q := by
    rcases q with ⟨⟨w₁, ⟨t, ht⟩⟩, ⟨w₂, ⟨f, hf⟩⟩⟩
    rfl

private def forestWithSkeletonTupleEquiv (g : ContextFreeGrammar T) (hg : g.IsEpsFree) :
    ∀ (symbs : List (Symbol T g.NT)) {n : ℕ} (hn : symbs.length = n)
      (skels : Fin n → TreeAutomata.SkeletalTree T),
      ForestWithSkeleton g hg symbs hn skels ≃
        ∀ i : Fin n, ParseTreeWithSkeleton g hg (symbs[i.1]'(by omega)) (skels i)
  | [], n, hn, skels => by
    subst hn
    exact (forestWithSkeletonNilEquiv g hg skels).trans
      ⟨fun _ i => i.elim0, fun _ => PUnit.unit, fun _ => rfl, fun f => funext fun i => i.elim0⟩
  | X :: xs, n, hn, skels => by
    cases n with
    | zero => simp at hn
    | succ m =>
      refine (forestWithSkeletonConsEquiv g hg X xs hn skels).trans ?_
      refine Equiv.prodCongr (Equiv.refl _)
        (forestWithSkeletonTupleEquiv g hg xs (Nat.succ.inj hn) (fun i => skels i.succ)) |>.trans ?_
      exact
        { toFun := fun q i => Fin.cases q.1 q.2 i
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun q => by
            rcases q with ⟨q₁, q₂⟩
            rfl
          right_inv := fun f => by
            funext i
            refine Fin.cases rfl (fun _ => rfl) i }

private theorem forestWithSkeleton_weight_eq_prod {R : Type v} [CommSemiring R]
    (W : Weighted T R) (hg : W.grammar.IsEpsFree) :
    ∀ (symbs : List (Symbol T W.grammar.NT)) {n : ℕ} (hn : symbs.length = n)
      (skels : Fin n → TreeAutomata.SkeletalTree T)
      (p : ForestWithSkeleton W.grammar hg symbs hn skels),
      p.2.1.weight W =
        ∏ i : Fin n, (forestWithSkeletonTupleEquiv W.grammar hg symbs hn skels p i).2.1.weight W
  | [], n, hn, skels, p => by
    subst hn
    rcases p with ⟨w, ⟨f, hf⟩⟩
    cases f
    simp
  | X :: xs, n, hn, skels, p => by
    cases n with
    | zero => simp at hn
    | succ m =>
      rcases p with ⟨w, ⟨f, hf⟩⟩
      cases f with
      | cons t f' =>
        rw [Fin.prod_univ_succ]
        rw [Forest.weight_cons]
        congr 1
        exact forestWithSkeleton_weight_eq_prod W hg xs (Nat.succ.inj hn) (fun i => skels i.succ)
          ⟨_, ⟨f', fun i => by simpa using hf i.succ⟩⟩

private def parseTreeAsNode {g : ContextFreeGrammar T} {X : Symbol T g.NT} {w : List T} :
    g.ParseTree X w → ∀ (V : g.NT), X = .nonterminal V →
      Σ r : ContextFreeRule T g.NT, { _hr : r ∈ g.rules // r.input = V } × g.Forest r.output w
  | .leaf _, _, h => False.elim (by cases h)
  | .node r hr f, _, h => ⟨r, ⟨hr, Symbol.nonterminal.inj h⟩, f⟩

private theorem parseTreeAsNode_skeleton {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {V : g.NT} {w : List T} (t : g.ParseTree (.nonterminal V) w)
    {s : TreeAutomata.SkeletalTree T} (ht : t.skeleton hg = s) :
    let p := parseTreeAsNode t V rfl
    (ParseTree.node p.1 p.2.1.1 p.2.2).skeleton hg = s := by
  cases t
  exact ht

private theorem parseTree_node_output_length {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {w : List T} (f : g.Forest r.output w)
    {k : ℕ} (children : Fin (k + 1) → TreeAutomata.SkeletalTree T)
    (hs : (ParseTree.node r hr f).skeleton hg = TreeAutomata.SkeletalTree.internal children) :
    r.output.length = k + 1 := by
  have hpos : 0 < r.output.length := hg.output_length_pos hr
  have hs' :
      TreeAutomata.SkeletalTree.internal (k := r.output.length - 1)
        (fun i => (f.skeletonList hg).get
          (i.cast ((f.length_skeletonList hg).trans (Nat.sub_add_cancel hpos).symm).symm)) =
        TreeAutomata.SkeletalTree.internal (k := k) children := hs
  cases hs'
  omega

private theorem parseTree_node_skeletonList {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {w : List T} (f : g.Forest r.output w)
    {k : ℕ} (hk : r.output.length = k + 1)
    (children : Fin (k + 1) → TreeAutomata.SkeletalTree T)
    (hs : (ParseTree.node r hr f).skeleton hg = TreeAutomata.SkeletalTree.internal children)
    (i : Fin (k + 1)) :
    (f.skeletonList hg).get (i.cast ((f.length_skeletonList hg).trans hk).symm) = children i := by
  rw [ParseTree.skeleton_node hg hr f hk] at hs
  have hfun :
      (fun j : Fin (k + 1) =>
        (f.skeletonList hg).get (j.cast ((f.length_skeletonList hg).trans hk).symm)) =
        children := by
    cases hs
    rfl
  exact congrFun hfun i

private lemma forestWithSkeleton_node_ext {g : ContextFreeGrammar T} (hg : g.IsEpsFree)
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {k : ℕ} (hk : r.output.length = k + 1)
    {children : Fin (k + 1) → TreeAutomata.SkeletalTree T}
    (x y : ForestWithSkeleton g hg r.output hk children) (h : x = y)
    {hx : (ParseTree.node r hr x.2.1).skeleton hg = TreeAutomata.SkeletalTree.internal children}
    {hy : (ParseTree.node r hr y.2.1).skeleton hg = TreeAutomata.SkeletalTree.internal children} :
    (⟨x.1, ⟨ParseTree.node r hr x.2.1, hx⟩⟩ :
      ParseTreeWithSkeleton g hg (.nonterminal r.input)
        (TreeAutomata.SkeletalTree.internal children)) =
      ⟨y.1, ⟨ParseTree.node r hr y.2.1, hy⟩⟩ := by
  subst h
  rfl

private def parseTreeWithSkeletonInternalEquiv (g : ContextFreeGrammar T) (hg : g.IsEpsFree)
    [DecidableEq g.NT]
    (V : g.NT) {k : ℕ} (children : Fin (k + 1) → TreeAutomata.SkeletalTree T) :
    ParseTreeWithSkeleton g hg (.nonterminal V) (TreeAutomata.SkeletalTree.internal children) ≃
      Σ r : { r // r ∈ g.rules.filter (fun r => r.input = V ∧ r.output.length = k + 1) },
        ∀ i : Fin (k + 1),
          ParseTreeWithSkeleton g hg
            (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
            (children i) where
  toFun p :=
    let r := (parseTreeAsNode p.2.1 V rfl).1
    let hr := (parseTreeAsNode p.2.1 V rfl).2.1.1
    let hin := (parseTreeAsNode p.2.1 V rfl).2.1.2
    let f := (parseTreeAsNode p.2.1 V rfl).2.2
    let hts : (ParseTree.node r hr f).skeleton hg = TreeAutomata.SkeletalTree.internal children :=
      parseTreeAsNode_skeleton hg p.2.1 p.2.2
    let hk := parseTree_node_output_length hg hr f children hts
    ⟨⟨r, Finset.mem_filter.mpr ⟨hr, hin, hk⟩⟩,
      forestWithSkeletonTupleEquiv g hg r.output hk children
        ⟨p.1, ⟨f, parseTree_node_skeletonList hg hr f hk children hts⟩⟩⟩
  invFun q := by
    rcases q with ⟨⟨r, hr_mem⟩, tup⟩
    obtain ⟨hr, rfl, hk⟩ := Finset.mem_filter.mp hr_mem
    let fp := (forestWithSkeletonTupleEquiv g hg r.output hk children).symm tup
    refine ⟨fp.1, ⟨ParseTree.node r hr fp.2.1, ?_⟩⟩
    rw [ParseTree.skeleton_node hg hr fp.2.1 hk]
    congr 1
    funext i
    exact fp.2.2 i
  left_inv p := by
    rcases p with ⟨w, ⟨t, hs⟩⟩
    cases t with
    | node r hr f =>
      simp only
      let hk := parseTree_node_output_length hg hr f children hs
      let x : ForestWithSkeleton g hg r.output hk children :=
        ⟨w, ⟨f, parseTree_node_skeletonList hg hr f hk children hs⟩⟩
      exact forestWithSkeleton_node_ext hg r hr hk _ x
        ((forestWithSkeletonTupleEquiv g hg r.output hk children).left_inv x)
  right_inv q := by
    rcases q with ⟨⟨r, hr_mem⟩, tup⟩
    obtain ⟨hr, rfl, hk⟩ := Finset.mem_filter.mp hr_mem
    simp only
    have hright := (forestWithSkeletonTupleEquiv g hg r.output hk children).right_inv tup
    exact Sigma.ext rfl (heq_of_eq hright)

/-- There are only finitely many parse trees of an epsilon-free grammar `g` rooted at `X` with
any given skeletal projection `s`. -/
theorem finiteParseTreeWithSkeleton (g : ContextFreeGrammar T) (hg : g.IsEpsFree) :
    ∀ (s : TreeAutomata.SkeletalTree T) (X : Symbol T g.NT),
      Finite (ParseTreeWithSkeleton g hg X s)
  | .node (k := 0) b ch, X => by
    classical
    have hch : ch = Fin.elim0 := funext fun i => i.elim0
    subst hch
    let b' : T := b
    have hb : b = b' := rfl
    rw [hb]
    have hs_eq :
        (TreeAutomata.RankedTree.node (Ω := TreeAutomata.SkeletalAlphabet T) (k := 0)
          b' Fin.elim0 : TreeAutomata.SkeletalTree T) =
          TreeAutomata.SkeletalTree.leaf b' := rfl
    rw [hs_eq]
    cases X with
    | terminal a =>
      by_cases hab : a = b'
      · subst hab
        refine @Finite.of_subsingleton _ ?_
        refine ⟨fun ⟨w₁, ⟨t₁, h₁⟩⟩ ⟨w₂, ⟨t₂, h₂⟩⟩ => ?_⟩
        cases t₁
        cases t₂
        rfl
      · have hempty : IsEmpty (ParseTreeWithSkeleton g hg (.terminal a)
            (TreeAutomata.SkeletalTree.leaf b')) :=
          ⟨fun ⟨w, ⟨t, ht⟩⟩ => by
            cases t
            exact hab (TreeAutomata.RankedTree.leaf_injective ht)⟩
        exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ hempty)
    | nonterminal V =>
      have hempty : IsEmpty (ParseTreeWithSkeleton g hg (.nonterminal V)
          (TreeAutomata.SkeletalTree.leaf b')) :=
        ⟨fun ⟨w, ⟨t, ht⟩⟩ => by
          cases t with
          | node r hr f =>
            have hpos : 0 < r.output.length := hg.output_length_pos hr
            have hk : r.output.length = (r.output.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
            rw [ParseTree.skeleton_node hg hr f hk] at ht
            cases ht⟩
      exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ hempty)
  | .node (k := k + 1) σ children, X => by
    classical
    cases σ
    have hs_eq :
        (TreeAutomata.RankedTree.node (Ω := TreeAutomata.SkeletalAlphabet T) (k := k + 1)
          (PUnit.unit : TreeAutomata.SkeletalAlphabet T (k + 1))
          children : TreeAutomata.SkeletalTree T) =
          TreeAutomata.SkeletalTree.internal children := rfl
    rw [hs_eq]
    cases X with
    | terminal a =>
      have hempty : IsEmpty (ParseTreeWithSkeleton g hg (.terminal a)
          (TreeAutomata.SkeletalTree.internal children)) :=
        ⟨fun ⟨w, ⟨t, ht⟩⟩ => by
          cases t
          cases ht⟩
      exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ hempty)
    | nonterminal V =>
      have ih :
          ∀ (r : { r // r ∈ g.rules.filter (fun r => r.input = V ∧ r.output.length = k + 1) })
            (i : Fin (k + 1)),
            Finite (ParseTreeWithSkeleton g hg
              (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
              (children i)) :=
        fun r i => finiteParseTreeWithSkeleton g hg (children i) _
      exact Finite.of_equiv _ (parseTreeWithSkeletonInternalEquiv g hg V children).symm

/-- `Fintype` instance for parse trees of an epsilon-free grammar `g` rooted at `X` with given
skeleton `s`. -/
noncomputable instance instFintypeParseTreeWithSkeleton (g : ContextFreeGrammar T)
    (hg : g.IsEpsFree) (X : Symbol T g.NT) (s : TreeAutomata.SkeletalTree T) :
    Fintype (ParseTreeWithSkeleton g hg X s) :=
  @Fintype.ofFinite _ (finiteParseTreeWithSkeleton g hg s X)

/-- For an epsilon-free weighted grammar `W`, `W.skeletonWeightAt X s` equals the sum of weights
of all parse trees rooted at `X` whose skeletal projection is `s`. -/
theorem Weighted.skeletonWeightAt_eq_sum {R : Type v} [CommSemiring R]
    (W : Weighted T R) (hg : W.grammar.IsEpsFree) :
    ∀ (s : TreeAutomata.SkeletalTree T) (X : Symbol T W.grammar.NT),
      W.skeletonWeightAt X s =
        ∑ p : ParseTreeWithSkeleton W.grammar hg X s, p.2.1.weight W
  | .node (k := 0) b ch, X => by
    classical
    have hch : ch = Fin.elim0 := funext fun i => i.elim0
    subst hch
    let b' : T := b
    have hb : b = b' := rfl
    rw [hb]
    have hs_eq :
        (TreeAutomata.RankedTree.node (Ω := TreeAutomata.SkeletalAlphabet T) (k := 0)
          b' Fin.elim0 : TreeAutomata.SkeletalTree T) =
          TreeAutomata.SkeletalTree.leaf b' := rfl
    rw [hs_eq]
    cases X with
    | terminal a =>
      rw [Weighted.skeletonWeightAt_terminal_leaf]
      split_ifs with hab
      · subst hab
        let huniq : Unique (ParseTreeWithSkeleton W.grammar hg (.terminal a)
            (TreeAutomata.SkeletalTree.leaf a)) :=
          { default := ⟨[a], ⟨.leaf a, rfl⟩⟩
            uniq := fun ⟨w, ⟨t, ht⟩⟩ => by
              cases t
              rfl }
        rw [← ParseTree.weight_leaf W a]
        exact (@Fintype.sum_unique _ _ _ _ huniq
          (fun p : ParseTreeWithSkeleton W.grammar hg (.terminal a)
            (TreeAutomata.SkeletalTree.leaf a) => p.2.1.weight W)).symm
      · have hempty : IsEmpty (ParseTreeWithSkeleton W.grammar hg (.terminal a)
            (TreeAutomata.SkeletalTree.leaf b')) :=
          ⟨fun ⟨w, ⟨t, ht⟩⟩ => by
            cases t
            exact hab (TreeAutomata.RankedTree.leaf_injective ht)⟩
        exact (@Fintype.sum_empty _ _ _ _ hempty
          (fun p : ParseTreeWithSkeleton W.grammar hg (.terminal a)
            (TreeAutomata.SkeletalTree.leaf b') => p.2.1.weight W)).symm
    | nonterminal V =>
      rw [Weighted.skeletonWeightAt_nonterminal_leaf]
      have hempty : IsEmpty (ParseTreeWithSkeleton W.grammar hg (.nonterminal V)
          (TreeAutomata.SkeletalTree.leaf b')) :=
        ⟨fun ⟨w, ⟨t, ht⟩⟩ => by
          cases t with
          | node r hr f =>
            have hpos : 0 < r.output.length := hg.output_length_pos hr
            have hk : r.output.length = (r.output.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
            rw [ParseTree.skeleton_node hg hr f hk] at ht
            cases ht⟩
      exact (@Fintype.sum_empty _ _ _ _ hempty
        (fun p : ParseTreeWithSkeleton W.grammar hg (.nonterminal V)
          (TreeAutomata.SkeletalTree.leaf b') => p.2.1.weight W)).symm
  | .node (k := k + 1) σ children, X => by
    classical
    cases σ
    have hs_eq :
        (TreeAutomata.RankedTree.node (Ω := TreeAutomata.SkeletalAlphabet T) (k := k + 1)
          (PUnit.unit : TreeAutomata.SkeletalAlphabet T (k + 1))
          children : TreeAutomata.SkeletalTree T) =
          TreeAutomata.SkeletalTree.internal children := rfl
    rw [hs_eq]
    cases X with
    | terminal a =>
      rw [Weighted.skeletonWeightAt_terminal_internal]
      have hempty : IsEmpty (ParseTreeWithSkeleton W.grammar hg (.terminal a)
          (TreeAutomata.SkeletalTree.internal children)) :=
        ⟨fun ⟨w, ⟨t, ht⟩⟩ => by
          cases t
          cases ht⟩
      exact (@Fintype.sum_empty _ _ _ _ hempty
        (fun p : ParseTreeWithSkeleton W.grammar hg (.terminal a)
          (TreeAutomata.SkeletalTree.internal children) => p.2.1.weight W)).symm
    | nonterminal V =>
      rw [Weighted.skeletonWeightAt_nonterminal_internal_attach]
      let e := parseTreeWithSkeletonInternalEquiv W.grammar hg V children
      have hsum :
          (∑ p : ParseTreeWithSkeleton W.grammar hg (.nonterminal V)
              (TreeAutomata.SkeletalTree.internal children), p.2.1.weight W) =
            ∑ q : (Σ r : { r // r ∈ W.grammar.rules.filter
                (fun r => r.input = V ∧ r.output.length = k + 1) },
              ∀ i : Fin (k + 1), ParseTreeWithSkeleton W.grammar hg
                (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
                (children i)),
              W.weight q.1.1 * ∏ i : Fin (k + 1), (q.2 i).2.1.weight W := by
        refine Fintype.sum_equiv e _ _ (fun p => ?_)
        rcases p with ⟨w, ⟨t, hs⟩⟩
        cases t with
        | node r hr f =>
          let hk := parseTree_node_output_length hg hr f children hs
          let x : ForestWithSkeleton W.grammar hg r.output hk children :=
            ⟨w, ⟨f, parseTree_node_skeletonList hg hr f hk children hs⟩⟩
          change (ParseTree.node r hr x.2.1).weight W =
            W.weight r * ∏ i : Fin (k + 1),
              (forestWithSkeletonTupleEquiv W.grammar hg r.output hk children x i).2.1.weight W
          rw [ParseTree.weight_node, forestWithSkeleton_weight_eq_prod W hg r.output hk children x]
      rw [hsum, Fintype.sum_sigma]
      have hrule :
          ∀ r : { r // r ∈ W.grammar.rules.filter
              (fun r => r.input = V ∧ r.output.length = k + 1) },
            (∑ f : (∀ i : Fin (k + 1), ParseTreeWithSkeleton W.grammar hg
                (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
                (children i)),
              W.weight r.1 * ∏ i : Fin (k + 1), (f i).2.1.weight W) =
              W.weight r.1 * ∏ i : Fin (k + 1),
                W.skeletonWeightAt
                  (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
                  (children i) := by
        intro r
        rw [← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (i : Fin (k + 1))
          (p : ParseTreeWithSkeleton W.grammar hg
            (r.1.output[i.1]'(by have := (Finset.mem_filter.mp r.2).2.2; have := i.2; omega))
            (children i)) => p.2.1.weight W)]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (Weighted.skeletonWeightAt_eq_sum W hg (children i) _).symm
      simp_rw [hrule]
      rw [Finset.univ_eq_attach]

/-- For a structurally unambiguous epsilon-free weighted grammar `W`, the skeletal series value
at the skeleton of any root parse tree `t` equals `t.weight W`. -/
theorem Weighted.skeletalSeries_eq_weight_of_isStructurallyUnambiguous {R : Type v} [CommSemiring R]
    (W : Weighted T R) (hg : W.grammar.IsEpsFree)
    (hsu : W.grammar.IsStructurallyUnambiguous hg) {w : List T}
    (t : W.grammar.ParseTree (.nonterminal W.grammar.initial) w) :
    W.skeletalSeries (t.skeleton hg) = t.weight W := by
  classical
  rw [Weighted.skeletalSeries_apply, Weighted.skeletonWeightAt_eq_sum W hg (t.skeleton hg)]
  let x₀ : ParseTreeWithSkeleton W.grammar hg (.nonterminal W.grammar.initial) (t.skeleton hg) :=
    ⟨w, ⟨t, rfl⟩⟩
  refine Finset.sum_eq_single x₀ (fun p _ hp => absurd ?_ hp)
    (fun h => absurd (Finset.mem_univ _) h)
  rcases p with ⟨w', ⟨t', ht'⟩⟩
  have hw : w' = w := by
    calc w' = (t'.skeleton hg).yield := (t'.yield_skeleton hg).symm
      _ = (t.skeleton hg).yield := by rw [ht']
      _ = w := t.yield_skeleton hg
  subst hw
  have ht : t' = t := hsu t' t ht'
  subst ht
  rfl

end TreeAndWordSeries

/-! ### Concrete Non-Degenerate PCFG Witness -/

section ConcreteWitness

/-- Underlying grammar of `sampleBinaryPCFG`: `S → S S | false | true` over terminal alphabet
`Bool` and nonterminal `Unit`. -/
abbrev sampleBinaryGrammar : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules :=
    { ⟨(), [.nonterminal (), .nonterminal ()]⟩,
      ⟨(), [.terminal false]⟩,
      ⟨(), [.terminal true]⟩ }

/-- Concrete binary probabilistic context-free grammar over `Bool` and `ℝ`:
`S → S S [1/2] | false [1/4] | true [1/4]`. -/
noncomputable abbrev sampleBinaryPCFG : Weighted Bool ℝ where
  grammar := sampleBinaryGrammar
  weight r :=
    match r.output with
    | [.nonterminal (), .nonterminal ()] => 1 / 2
    | [.terminal false] => 1 / 4
    | [.terminal true] => 1 / 4
    | _ => 0

/-- Unfolding lemma for the underlying grammar of `sampleBinaryPCFG`. -/
theorem sampleBinaryPCFG_grammar : sampleBinaryPCFG.grammar = sampleBinaryGrammar := by rfl

private lemma mem_sampleBinaryGrammar_rules {r : ContextFreeRule Bool Unit}
    (hr : r ∈ sampleBinaryGrammar.rules) :
    r = ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∨
      r = ⟨(), [.terminal false]⟩ ∨
      r = ⟨(), [.terminal true]⟩ := by
  simpa [Finset.mem_insert, Finset.mem_singleton] using hr

/-- `sampleBinaryPCFG` has an epsilon-free underlying grammar. -/
theorem sampleBinaryPCFG_isEpsFree : sampleBinaryPCFG.grammar.IsEpsFree := by
  intro r hr
  rcases mem_sampleBinaryGrammar_rules hr with rfl | rfl | rfl <;> decide

/-- `sampleBinaryPCFG` has an invertible underlying grammar. -/
theorem sampleBinaryPCFG_isInvertible : sampleBinaryPCFG.grammar.IsInvertible := by
  intro r₁ _ r₂ _ _
  cases r₁.input
  cases r₂.input
  rfl

/-- `sampleBinaryPCFG` is nonnegative. -/
theorem sampleBinaryPCFG_isNonneg : sampleBinaryPCFG.IsNonneg := by
  intro r hr
  rcases mem_sampleBinaryGrammar_rules hr with rfl | rfl | rfl <;> norm_num

private lemma sampleBinaryPCFG_rules_filter :
    (sampleBinaryPCFG.grammar.rules.filter (fun r => r.input = ())) =
      { (⟨(), [.nonterminal (), .nonterminal ()]⟩ : ContextFreeRule Bool Unit),
        ⟨(), [.terminal false]⟩,
        ⟨(), [.terminal true]⟩ } := by
  ext r
  simp

/-- `sampleBinaryPCFG` is a valid probabilistic context-free grammar. -/
theorem sampleBinaryPCFG_isProbabilistic : sampleBinaryPCFG.IsProbabilistic := by
  rw [Weighted.isProbabilistic_iff]
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases mem_sampleBinaryGrammar_rules hr with rfl | rfl | rfl <;> norm_num
  · intro V
    cases V
    rw [sampleBinaryPCFG_rules_filter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · norm_num
    · decide
    · decide

/-- Concrete 2-leaf skeletal tree `?(?(false), ?(true))` corresponding to the derivation
`S → S S → false true` in `sampleBinaryPCFG`. -/
def sampleTwoLeafSkeleton : TreeAutomata.SkeletalTree Bool :=
  TreeAutomata.SkeletalTree.internal (k := 1)
    (fun i : Fin 2 =>
      if i = 0 then
        TreeAutomata.SkeletalTree.internal (k := 0) (fun _ => TreeAutomata.SkeletalTree.leaf false)
      else
        TreeAutomata.SkeletalTree.internal (k := 0) (fun _ => TreeAutomata.SkeletalTree.leaf true))

/-- Unfolding lemma for `sampleTwoLeafSkeleton`. -/
theorem sampleTwoLeafSkeleton_def :
    sampleTwoLeafSkeleton =
      TreeAutomata.SkeletalTree.internal (k := 1)
        (fun i : Fin 2 =>
          if i = 0 then
            TreeAutomata.SkeletalTree.internal (k := 0)
              (fun _ => TreeAutomata.SkeletalTree.leaf false)
          else
            TreeAutomata.SkeletalTree.internal (k := 0)
              (fun _ => TreeAutomata.SkeletalTree.leaf true)) := by rfl

/-- Evaluation of `sampleBinaryPCFG.skeletalSeries` on `sampleTwoLeafSkeleton` equals `1 / 32`. -/
theorem sampleBinaryPCFG_skeletalSeries_twoLeaf :
    sampleBinaryPCFG.skeletalSeries sampleTwoLeafSkeleton = 1 / 32 := by
  have hfilt_eq :
      ∀ (inst : DecidablePred (fun r : ContextFreeRule Bool Unit => r.input = ())),
        @Finset.filter (ContextFreeRule Bool Unit) (fun r => r.input = ()) inst
          sampleBinaryPCFG.grammar.rules =
          { (⟨(), [.nonterminal (), .nonterminal ()]⟩ : ContextFreeRule Bool Unit),
            ⟨(), [.terminal false]⟩,
            ⟨(), [.terminal true]⟩ } := by
    intro inst
    ext r
    simp
  have hfalse :
      sampleBinaryPCFG.skeletonWeightAt (.nonterminal ())
        (TreeAutomata.SkeletalTree.internal (k := 0)
          (fun _ => TreeAutomata.SkeletalTree.leaf false)) = 1 / 4 := by
    rw [Weighted.skeletonWeightAt_nonterminal_internal, hfilt_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceDIte,
      Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Fin.val_zero,
      List.getElem_cons_zero]
    rw [Weighted.skeletonWeightAt_terminal_leaf, Weighted.skeletonWeightAt_terminal_leaf]
    norm_num
  have htrue :
      sampleBinaryPCFG.skeletonWeightAt (.nonterminal ())
        (TreeAutomata.SkeletalTree.internal (k := 0)
          (fun _ => TreeAutomata.SkeletalTree.leaf true)) = 1 / 4 := by
    rw [Weighted.skeletonWeightAt_nonterminal_internal, hfilt_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceDIte,
      Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Fin.val_zero,
      List.getElem_cons_zero]
    rw [Weighted.skeletonWeightAt_terminal_leaf, Weighted.skeletonWeightAt_terminal_leaf]
    norm_num
  rw [Weighted.skeletalSeries_apply, sampleTwoLeafSkeleton_def,
    Weighted.skeletonWeightAt_nonterminal_internal, hfilt_eq,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceDIte,
    Fin.prod_univ_two, Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hfalse, htrue]
  norm_num

end ConcreteWitness

end ContextFreeGrammar
