module

public import PaperLib.Computability.QueryComplexity.DecisionTree

/-!
# Step-Counted Dependent-Query Oracle Algorithms

This module develops the general dependent-query, step-counted deterministic oracle decision-tree
model `QueryComplexity.OracleAlg` over an arbitrary query type $Q$, dependent answer family
$A : Q \to \mathrm{Type}^*$, and return type $R$:
1. Inductive syntax `QueryComplexity.OracleAlg` with zero-cost leaf return `pure`, explicit
   non-query arithmetic/bookkeeping step charge `step`, and dependent oracle query `query`, together
   with path evaluation `QueryComplexity.OracleAlg.run`, total step cost
   `QueryComplexity.OracleAlg.steps` (charging $1$ per oracle query plus all `step` charges along
   the execution path), query count `QueryComplexity.OracleAlg.queries`, and the fundamental
   dominance `QueryComplexity.OracleAlg.queries_le_steps`.
2. Cost and composition combinators: root bookkeeping charge `QueryComplexity.OracleAlg.addCost`,
   single-query primitive `QueryComplexity.OracleAlg.singleQuery`, sequential composition
   `QueryComplexity.OracleAlg.bind`, functorial output map `QueryComplexity.OracleAlg.map`, and
   step-charged output map `QueryComplexity.OracleAlg.mapWithCost`, proving the monadic identity and
   associativity laws (`QueryComplexity.OracleAlg.pure_bind`, `QueryComplexity.OracleAlg.bind_pure`,
   `QueryComplexity.OracleAlg.bind_assoc`), functorial laws (`QueryComplexity.OracleAlg.map_id`,
   `QueryComplexity.OracleAlg.map_comp`), and `Monad` / `LawfulMonad` instances.
3. Finite-loop combinators: dependent-query monadic finite fold `QueryComplexity.OracleAlg.foldFin`
   (unifying with `Fin.foldlM` and tracking `Fin.foldl` state with exact additive step and query
   accumulation bounds) and range map `QueryComplexity.OracleAlg.forRange` for $O(n)$ and $O(n^2)$
   oracle loops.
4. Worst-case step and query complexity predicates and suprema over arbitrary and finite oracle
   families (`QueryComplexity.OracleAlg.HasStepBound`, `QueryComplexity.OracleAlg.HasQueryBound`,
   `QueryComplexity.OracleAlg.worstCaseSteps`, `QueryComplexity.OracleAlg.worstCaseQueries`), and
   the canonical embedding `QueryComplexity.OracleAlg.ofDTree` from homogeneous decision trees
   `QueryComplexity.DTree` preserving evaluation and path query/step counts.

## Main declarations

- `QueryComplexity.OracleAlg`, `QueryComplexity.OracleAlg.run`,
  `QueryComplexity.OracleAlg.steps`, `QueryComplexity.OracleAlg.queries`,
  `QueryComplexity.OracleAlg.queries_le_steps`: dependent-query step-counted oracle decision trees,
  path evaluation, total step count, query count, and query-vs-step dominance.
- `QueryComplexity.OracleAlg.addCost`, `QueryComplexity.OracleAlg.singleQuery`,
  `QueryComplexity.OracleAlg.bind`, `QueryComplexity.OracleAlg.map`,
  `QueryComplexity.OracleAlg.mapWithCost`, `QueryComplexity.OracleAlg.instMonad`,
  `QueryComplexity.OracleAlg.instLawfulMonad`: cost charging, single-query primitive, sequential
  composition, functorial maps, and monadic structure.
- `QueryComplexity.OracleAlg.foldFin`, `QueryComplexity.OracleAlg.forRange`: step-counted finite
  folds and indexed array/tuple construction loops.
- `QueryComplexity.OracleAlg.HasStepBound`, `QueryComplexity.OracleAlg.HasQueryBound`,
  `QueryComplexity.OracleAlg.worstCaseSteps`, `QueryComplexity.OracleAlg.worstCaseQueries`:
  worst-case step and query complexity bounds and finite-family suprema.
- `QueryComplexity.OracleAlg.ofDTree`, `QueryComplexity.OracleAlg.run_ofDTree`,
  `QueryComplexity.OracleAlg.steps_ofDTree`, `QueryComplexity.OracleAlg.queries_ofDTree`: canonical
  embedding of homogeneous `QueryComplexity.DTree` decision trees.
-/

@[expose] public section

/- Explicit universe variables `u`, `v`, `w` parameterize the query type `Q : Type u`, dependent
answer family `A : Q → Type v`, and return type `R : Type w` of `OracleAlg Q A R` in
`Type (max u v w)`, and specialize `R` to `Type (max u v)` for
`Monad (OracleAlg.{u, v, max u v} Q A)`. -/
universe u v w

section OracleAlg

namespace QueryComplexity

/-- Finite-depth deterministic step-counted oracle decision tree over query type $Q$, dependent
answer family $A : Q \to \mathrm{Type}^*$, and return type $R$. Leaves `pure ret` return `ret : R`
at zero cost, `step cost next` charges `cost : ℕ` local arithmetic/bookkeeping operations before
continuing with `next`, and `query q next` issues query $q \in Q$ (charging $1$ query step) and
branches on the answer $a \in A(q)$. -/
inductive OracleAlg (Q : Type u) (A : Q → Type v) (R : Type w) : Type (max u v w) where
  /-- Return a value `ret : R` immediately with zero additional step or query cost. -/
  | pure (ret : R) : OracleAlg Q A R
  /-- Charge `cost : ℕ` non-query arithmetic/bookkeeping steps and continue as `next`. -/
  | step (cost : ℕ) (next : OracleAlg Q A R) : OracleAlg Q A R
  /-- Issue oracle query `q : Q` (charging $1$ step and $1$ query) and branch on `A q`. -/
  | query (q : Q) (next : A q → OracleAlg Q A R) : OracleAlg Q A R

namespace OracleAlg

variable {Q : Type*} {A : Q → Type*} {R S T : Type*}

/-- Execute `alg : OracleAlg Q A R` against a dependent oracle $O : (q : Q) \to A(q)$ to obtain its
output value in $R$. -/
def run (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) : R :=
  match alg with
  | .pure ret => ret
  | .step _ next => next.run O
  | .query q next => (next (O q)).run O

/-- Definitional unfolding of `QueryComplexity.OracleAlg.run`. -/
lemma run_def (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    alg.run O =
      match alg with
      | .pure ret => ret
      | .step _ next => next.run O
      | .query q next => (next (O q)).run O := by
  cases alg <;> rfl

/-- Evaluating a leaf `QueryComplexity.OracleAlg.pure` at `ret` on oracle $O$ returns `ret`. -/
@[simp, grind =]
lemma run_pure (ret : R) (O : ∀ q : Q, A q) :
    (OracleAlg.pure (Q := Q) (A := A) ret).run O = ret := rfl

/-- Evaluating a bookkeeping node `QueryComplexity.OracleAlg.step` ignores the step charge and
evaluates its continuation on oracle $O$. -/
@[simp, grind =]
lemma run_step (cost : ℕ) (next : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (OracleAlg.step cost next).run O = next.run O := rfl

/-- Evaluating a query node `QueryComplexity.OracleAlg.query` passes $O(q)$ to the continuation and
evaluates the resulting branch on oracle $O$. -/
@[simp, grind =]
lemma run_query (q : Q) (next : A q → OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (OracleAlg.query q next).run O = (next (O q)).run O := rfl

/-- Total execution step count (oracle queries plus explicit `step` arithmetic/bookkeeping charges)
incurred when running `alg : OracleAlg Q A R` against oracle $O : (q : Q) \to A(q)$. -/
def steps (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) : ℕ :=
  match alg with
  | .pure _ => 0
  | .step cost next => cost + next.steps O
  | .query q next => 1 + (next (O q)).steps O

/-- Definitional unfolding of `QueryComplexity.OracleAlg.steps`. -/
lemma steps_def (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    alg.steps O =
      match alg with
      | .pure _ => 0
      | .step cost next => cost + next.steps O
      | .query q next => 1 + (next (O q)).steps O := by
  cases alg <;> rfl

/-- A leaf `QueryComplexity.OracleAlg.pure` incurs $0$ steps against any oracle $O$. -/
@[simp, grind =]
lemma steps_pure (ret : R) (O : ∀ q : Q, A q) :
    (OracleAlg.pure (Q := Q) (A := A) ret).steps O = 0 := rfl

/-- A bookkeeping node `QueryComplexity.OracleAlg.step` incurs `cost` plus the steps of its
continuation against oracle $O$. -/
@[simp, grind =]
lemma steps_step (cost : ℕ) (next : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (OracleAlg.step cost next).steps O = cost + next.steps O := rfl

/-- A query node `QueryComplexity.OracleAlg.query` incurs $1$ plus the steps of the continuation on
answer $O(q)$ against oracle $O$. -/
@[simp, grind =]
lemma steps_query (q : Q) (next : A q → OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (OracleAlg.query q next).steps O = 1 + (next (O q)).steps O := rfl

/-- Number of oracle queries issued when running `alg : OracleAlg Q A R` against oracle
$O : (q : Q) \to A(q)$. -/
def queries (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) : ℕ :=
  match alg with
  | .pure _ => 0
  | .step _ next => next.queries O
  | .query q next => 1 + (next (O q)).queries O

/-- Definitional unfolding of `QueryComplexity.OracleAlg.queries`. -/
lemma queries_def (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    alg.queries O =
      match alg with
      | .pure _ => 0
      | .step _ next => next.queries O
      | .query q next => 1 + (next (O q)).queries O := by
  cases alg <;> rfl

/-- A leaf `QueryComplexity.OracleAlg.pure` issues $0$ oracle queries against any oracle $O$. -/
@[simp, grind =]
lemma queries_pure (ret : R) (O : ∀ q : Q, A q) :
    (OracleAlg.pure (Q := Q) (A := A) ret).queries O = 0 := rfl

/-- A bookkeeping node `QueryComplexity.OracleAlg.step` issues the same number of queries as its
continuation against oracle $O$. -/
@[simp, grind =]
lemma queries_step (cost : ℕ) (next : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (OracleAlg.step cost next).queries O = next.queries O := rfl

/-- A query node `QueryComplexity.OracleAlg.query` issues $1$ plus the queries of the continuation
on answer $O(q)$ against oracle $O$. -/
@[simp, grind =]
lemma queries_query (q : Q) (next : A q → OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (OracleAlg.query q next).queries O = 1 + (next (O q)).queries O := rfl

/-- Every oracle query contributes $1$ to `QueryComplexity.OracleAlg.steps`, so the query count of
any algorithm against any oracle is bounded above by its total step count. -/
theorem queries_le_steps (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    alg.queries O ≤ alg.steps O := by
  induction alg with
  | pure _ => exact le_rfl
  | step cost next ih =>
    simp only [queries_step, steps_step]
    omega
  | query q next ih =>
    simp only [queries_query, steps_query]
    have h := ih (O q)
    omega

/-- Prepend `cost : ℕ` non-query arithmetic/bookkeeping steps to `alg : OracleAlg Q A R`. -/
def addCost (cost : ℕ) (alg : OracleAlg Q A R) : OracleAlg Q A R := .step cost alg

/-- Definitional equality for `QueryComplexity.OracleAlg.addCost`. -/
lemma addCost_def (cost : ℕ) (alg : OracleAlg Q A R) : alg.addCost cost = .step cost alg := rfl

/-- Prepending `cost` bookkeeping steps leaves the output of `alg` unchanged. -/
@[simp, grind =]
lemma run_addCost (cost : ℕ) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.addCost cost).run O = alg.run O := rfl

/-- Prepending `cost` bookkeeping steps adds `cost` to the total step count of `alg`. -/
@[simp, grind =]
lemma steps_addCost (cost : ℕ) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.addCost cost).steps O = cost + alg.steps O := rfl

/-- Prepending `cost` bookkeeping steps leaves the query count of `alg` unchanged. -/
@[simp, grind =]
lemma queries_addCost (cost : ℕ) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.addCost cost).queries O = alg.queries O := rfl

/-- Issue a single oracle query `q : Q` and immediately return its answer in `A q` ($1$ step, $1$
query). -/
def singleQuery (q : Q) : OracleAlg Q A (A q) := .query q .pure

/-- Definitional equality for `QueryComplexity.OracleAlg.singleQuery`. -/
lemma singleQuery_def (q : Q) : singleQuery (A := A) q = .query q .pure := rfl

/-- Running `QueryComplexity.OracleAlg.singleQuery` at `q` against $O$ returns $O(q)$. -/
@[simp, grind =]
lemma run_singleQuery (q : Q) (O : ∀ q : Q, A q) : (singleQuery q).run O = O q := rfl

/-- `QueryComplexity.OracleAlg.singleQuery` incurs $1$ total step against any oracle $O$. -/
@[simp, grind =]
lemma steps_singleQuery (q : Q) (O : ∀ q : Q, A q) : (singleQuery q).steps O = 1 := rfl

/-- `QueryComplexity.OracleAlg.singleQuery` issues $1$ oracle query against any oracle $O$. -/
@[simp, grind =]
lemma queries_singleQuery (q : Q) (O : ∀ q : Q, A q) : (singleQuery q).queries O = 1 := rfl

/-- Sequential composition (`bind`) of `OracleAlg` decision trees, feeding the output of `alg` into
continuation `k` and accumulating all query and arithmetic step costs along the execution path. -/
def bind (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S) : OracleAlg Q A S :=
  match alg with
  | .pure ret => k ret
  | .step cost next => .step cost (next.bind k)
  | .query q next => .query q (fun a ↦ (next a).bind k)

/-- Definitional unfolding of `QueryComplexity.OracleAlg.bind`. -/
lemma bind_def (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S) :
    alg.bind k =
      match alg with
      | .pure ret => k ret
      | .step cost next => .step cost (next.bind k)
      | .query q next => .query q (fun a ↦ (next a).bind k) := by
  cases alg <;> rfl

/-- Left identity law for `QueryComplexity.OracleAlg.bind`: binding `pure ret` with `k` equals
`k ret`. -/
@[simp, grind =]
theorem pure_bind (ret : R) (k : R → OracleAlg Q A S) :
    (OracleAlg.pure (Q := Q) (A := A) ret).bind k = k ret := rfl

/-- Binding a bookkeeping node `QueryComplexity.OracleAlg.step` with `k` commutes past the step
charge. -/
@[simp, grind =]
lemma step_bind (cost : ℕ) (next : OracleAlg Q A R) (k : R → OracleAlg Q A S) :
    (OracleAlg.step cost next).bind k = .step cost (next.bind k) := rfl

/-- Binding a query node `QueryComplexity.OracleAlg.query` with `k` binds each answer branch with
`k`. -/
@[simp, grind =]
lemma query_bind (q : Q) (next : A q → OracleAlg Q A R) (k : R → OracleAlg Q A S) :
    (OracleAlg.query q next).bind k = .query q (fun a ↦ (next a).bind k) := rfl

/-- Binding an algorithm prefixed with `QueryComplexity.OracleAlg.addCost` commutes with
`addCost`. -/
@[simp, grind =]
lemma addCost_bind (cost : ℕ) (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S) :
    (alg.addCost cost).bind k = (alg.bind k).addCost cost := rfl

/-- Right identity law for `QueryComplexity.OracleAlg.bind`: binding `alg` with `pure` returns
`alg`. -/
@[simp, grind =]
theorem bind_pure (alg : OracleAlg Q A R) : alg.bind OracleAlg.pure = alg := by
  induction alg with
  | pure _ => rfl
  | step cost _ ih => exact congrArg (OracleAlg.step cost) ih
  | query q _ ih => exact congrArg (OracleAlg.query q) (funext ih)

/-- Associativity law for `QueryComplexity.OracleAlg.bind`. -/
@[simp, grind =]
theorem bind_assoc (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S)
    (h : S → OracleAlg Q A T) :
    (alg.bind k).bind h = alg.bind (fun r ↦ (k r).bind h) := by
  induction alg with
  | pure _ => rfl
  | step cost _ ih => exact congrArg (OracleAlg.step cost) ih
  | query q _ ih => exact congrArg (OracleAlg.query q) (funext ih)

/-- Output of sequential composition `alg.bind k` against oracle $O$. -/
@[simp, grind =]
theorem run_bind (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S) (O : ∀ q : Q, A q) :
    (alg.bind k).run O = (k (alg.run O)).run O := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => exact ih (O q)

/-- Step count of sequential composition `alg.bind k` against oracle $O$ equals the sum of the
steps of `alg` and the steps of `k (alg.run O)`. -/
@[simp, grind =]
theorem steps_bind (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S) (O : ∀ q : Q, A q) :
    (alg.bind k).steps O = alg.steps O + (k (alg.run O)).steps O := by
  induction alg with
  | pure _ => simp only [pure_bind, steps_pure, run_pure, Nat.zero_add]
  | step cost _ ih => simp only [step_bind, steps_step, run_step, ih, Nat.add_assoc]
  | query q _ ih => simp only [query_bind, steps_query, run_query, ih (O q), Nat.add_assoc]

/-- Query count of sequential composition `alg.bind k` against oracle $O$ equals the sum of the
queries of `alg` and the queries of `k (alg.run O)`. -/
@[simp, grind =]
theorem queries_bind (alg : OracleAlg Q A R) (k : R → OracleAlg Q A S) (O : ∀ q : Q, A q) :
    (alg.bind k).queries O = alg.queries O + (k (alg.run O)).queries O := by
  induction alg with
  | pure _ => simp only [pure_bind, queries_pure, run_pure, Nat.zero_add]
  | step _ _ ih => exact ih
  | query q _ ih => simp only [query_bind, queries_query, run_query, ih (O q), Nat.add_assoc]

end OracleAlg

end QueryComplexity

end OracleAlg

section FunctorMaps

namespace QueryComplexity.OracleAlg

variable {Q : Type*} {A : Q → Type*} {R S T : Type*}

/-- Functorial output map on `OracleAlg Q A R` with zero extra step cost. -/
def map (f : R → S) (alg : OracleAlg Q A R) : OracleAlg Q A S :=
  alg.bind (fun r ↦ .pure (f r))

/-- Definitional equality for `QueryComplexity.OracleAlg.map`. -/
lemma map_def (f : R → S) (alg : OracleAlg Q A R) :
    alg.map f = alg.bind (fun r ↦ .pure (f r)) := rfl

/-- Mapping $f$ over a leaf `QueryComplexity.OracleAlg.pure` at `ret` returns `.pure (f ret)`. -/
@[simp, grind =]
lemma map_pure (f : R → S) (ret : R) :
    (OracleAlg.pure (Q := Q) (A := A) ret).map f = .pure (f ret) := rfl

/-- Mapping $f$ over a bookkeeping node `QueryComplexity.OracleAlg.step` commutes past the step
charge. -/
@[simp, grind =]
lemma map_step (f : R → S) (cost : ℕ) (next : OracleAlg Q A R) :
    (OracleAlg.step cost next).map f = .step cost (next.map f) := rfl

/-- Mapping $f$ over a query node `QueryComplexity.OracleAlg.query` maps each answer branch by
$f$. -/
@[simp, grind =]
lemma map_query (f : R → S) (q : Q) (next : A q → OracleAlg Q A R) :
    (OracleAlg.query q next).map f = .query q (fun a ↦ (next a).map f) := rfl

/-- Identity functoriality law for `QueryComplexity.OracleAlg.map`. -/
@[simp, grind =]
theorem map_id (alg : OracleAlg Q A R) : alg.map id = alg := alg.bind_pure

/-- Composition functoriality law for `QueryComplexity.OracleAlg.map`. -/
theorem map_comp (g : S → T) (f : R → S) (alg : OracleAlg Q A R) :
    (alg.map f).map g = alg.map (g ∘ f) := by
  simp only [map_def, bind_assoc, pure_bind, Function.comp_apply]

/-- Evaluating `alg.map f` against oracle $O$ applies $f$ to `alg.run O`. -/
@[simp, grind =]
theorem run_map (f : R → S) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.map f).run O = f (alg.run O) := by
  simp only [map_def, run_bind, run_pure]

/-- Zero-cost output mapping preserves the step count of `alg` against $O$. -/
@[simp, grind =]
theorem steps_map (f : R → S) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.map f).steps O = alg.steps O := by
  simp only [map_def, steps_bind, steps_pure, Nat.add_zero]

/-- Zero-cost output mapping preserves the query count of `alg` against $O$. -/
@[simp, grind =]
theorem queries_map (f : R → S) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.map f).queries O = alg.queries O := by
  simp only [map_def, queries_bind, queries_pure, Nat.add_zero]

/-- Transform the output of `alg : OracleAlg Q A R` by $f : R \to S$ while charging `extraCost : ℕ`
additional local arithmetic/bookkeeping steps upon completion. -/
def mapWithCost (extraCost : ℕ) (f : R → S) (alg : OracleAlg Q A R) : OracleAlg Q A S :=
  alg.bind (fun r ↦ .step extraCost (.pure (f r)))

/-- Definitional equality for `QueryComplexity.OracleAlg.mapWithCost`. -/
lemma mapWithCost_def (extraCost : ℕ) (f : R → S) (alg : OracleAlg Q A R) :
    alg.mapWithCost extraCost f = alg.bind (fun r ↦ .step extraCost (.pure (f r))) := rfl

/-- Evaluating `alg.mapWithCost extraCost f` against oracle $O$ applies $f$ to `alg.run O`. -/
@[simp, grind =]
theorem run_mapWithCost (extraCost : ℕ) (f : R → S) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.mapWithCost extraCost f).run O = f (alg.run O) := by
  simp only [mapWithCost_def, run_bind, run_step, run_pure]

/-- Mapping with `extraCost` adds `extraCost` to the total step count of `alg` against $O$. -/
@[simp, grind =]
theorem steps_mapWithCost (extraCost : ℕ) (f : R → S) (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (alg.mapWithCost extraCost f).steps O = alg.steps O + extraCost := by
  simp only [mapWithCost_def, steps_bind, steps_step, steps_pure, Nat.add_zero]

/-- Mapping with `extraCost` preserves the query count of `alg` against $O$. -/
@[simp, grind =]
theorem queries_mapWithCost (extraCost : ℕ) (f : R → S) (alg : OracleAlg Q A R)
    (O : ∀ q : Q, A q) :
    (alg.mapWithCost extraCost f).queries O = alg.queries O := by
  simp only [mapWithCost_def, queries_bind, queries_step, queries_pure, Nat.add_zero]

end QueryComplexity.OracleAlg

end FunctorMaps

section FiniteLoops

namespace QueryComplexity.OracleAlg

/- The `Monad` and `LawfulMonad` instances specialize the return universe of `OracleAlg` to
`max u v` so `OracleAlg.{u, v, max u v} Q A` is an endofunctor on `Type (max u v)`. -/

/-- Monadic structure on `OracleAlg.{u, v, max u v} Q A` induced by `pure`, `bind`, and `map`. -/
instance instMonad {Q : Type u} {A : Q → Type v} : Monad (OracleAlg.{u, v, max u v} Q A) where
  pure := OracleAlg.pure
  bind := OracleAlg.bind
  map := OracleAlg.map

/-- Lawful monad instance for `OracleAlg.{u, v, max u v} Q A`. -/
instance instLawfulMonad {Q : Type u} {A : Q → Type v} :
    LawfulMonad (OracleAlg.{u, v, max u v} Q A) :=
  LawfulMonad.mk'
    (id_map := OracleAlg.map_id)
    (pure_bind := OracleAlg.pure_bind)
    (bind_assoc := OracleAlg.bind_assoc)

variable {Q : Type*} {A : Q → Type*} {R : Type*}

/-- Universe-polymorphic step-counted monadic left fold over `Fin n`: starting from `init : R`,
sequentially executes `stepFn acc i` for $i = 0, \dots, n - 1$, accumulating all query and
arithmetic step costs. -/
def foldFin : (n : ℕ) → (R → Fin n → OracleAlg Q A R) → R → OracleAlg Q A R
  | 0, _, init => .pure init
  | n + 1, stepFn, init =>
    (stepFn init 0).bind (foldFin n (fun acc i ↦ stepFn acc i.succ))

/-- Definitional unfolding of `QueryComplexity.OracleAlg.foldFin`. -/
lemma foldFin_def (n : ℕ) (stepFn : R → Fin n → OracleAlg Q A R) (init : R) :
    foldFin n stepFn init =
      match n with
      | 0 => .pure init
      | n + 1 => (stepFn init 0).bind (foldFin n (fun acc i ↦ stepFn acc i.succ)) := by
  cases n <;> rfl

/-- Folding over `Fin 0` returns `init` immediately with zero cost. -/
@[simp, grind =]
lemma foldFin_zero (stepFn : R → Fin 0 → OracleAlg Q A R) (init : R) :
    foldFin 0 stepFn init = .pure init := rfl

/-- Left-unrolling identity for `QueryComplexity.OracleAlg.foldFin` on `Fin (n + 1)`. -/
@[simp, grind =]
lemma foldFin_succ (n : ℕ) (stepFn : R → Fin (n + 1) → OracleAlg Q A R) (init : R) :
    foldFin (n + 1) stepFn init =
      (stepFn init 0).bind (foldFin n (fun acc i ↦ stepFn acc i.succ)) := rfl

/-- Right-unrolling identity for `QueryComplexity.OracleAlg.foldFin`: folding over `Fin (n + 1)`
equals folding over the first $n$ indices via `Fin.castSucc` followed by executing `Fin.last n`. -/
theorem foldFin_succ_last (n : ℕ) (stepFn : R → Fin (n + 1) → OracleAlg Q A R) (init : R) :
    foldFin (n + 1) stepFn init =
      (foldFin n (fun acc i ↦ stepFn acc i.castSucc) init).bind
        (fun acc ↦ stepFn acc (Fin.last n)) := by
  induction n generalizing init with
  | zero =>
    rw [foldFin_succ, foldFin_zero, pure_bind, Fin.last_zero]
    exact (stepFn init 0).bind_pure
  | succ n ih =>
    simp only [foldFin_succ, bind_assoc]
    congr 1
    funext r
    exact ih (fun acc i ↦ stepFn acc i.succ) r

/-- Agreement between `QueryComplexity.OracleAlg.foldFin` and Mathlib's `Fin.foldlM` on
`OracleAlg.{u, v, max u v} Q A`. -/
theorem foldFin_eq_foldlM {Q : Type u} {A : Q → Type v} {R : Type (max u v)}
    (n : ℕ) (stepFn : R → Fin n → OracleAlg.{u, v, max u v} Q A R) (init : R) :
    foldFin n stepFn init = Fin.foldlM n stepFn init := by
  induction n generalizing init with
  | zero =>
    rw [Fin.foldlM_zero]
    rfl
  | succ n ih =>
    rw [foldFin_succ, Fin.foldlM_succ]
    exact congrArg (OracleAlg.bind (stepFn init 0)) (funext fun acc ↦ ih _ acc)

/-- Running `foldFin n stepFn init` against oracle $O$ computes the pure left fold `Fin.foldl` of
the step evaluations `fun acc i ↦ (stepFn acc i).run O`. -/
@[simp, grind =]
theorem run_foldFin (n : ℕ) (stepFn : R → Fin n → OracleAlg Q A R) (init : R)
    (O : ∀ q : Q, A q) :
    (foldFin n stepFn init).run O =
      Fin.foldl n (fun acc i ↦ (stepFn acc i).run O) init := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih => simp only [foldFin_succ, run_bind, Fin.foldl_succ, ih]

/-- Exact additive step-count formula for `QueryComplexity.OracleAlg.foldFin`: the total steps over
`Fin n` equal the sum over $i \in \mathrm{Fin}\,n$ of the step count at the intermediate state
produced by the prefix fold over $0, \dots, i - 1$. -/
theorem steps_foldFin_eq_sum (n : ℕ) (stepFn : R → Fin n → OracleAlg Q A R) (init : R)
    (O : ∀ q : Q, A q) :
    (foldFin n stepFn init).steps O =
      ∑ i : Fin n,
        (stepFn (Fin.foldl (i : ℕ)
          (fun acc (j : Fin (i : ℕ)) ↦
            (stepFn acc ⟨j, Nat.lt_trans j.isLt i.isLt⟩).run O) init) i).steps O := by
  induction n with
  | zero => simp only [foldFin_zero, steps_pure, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [foldFin_succ_last, steps_bind, run_foldFin,
      ih (fun acc i ↦ stepFn acc i.castSucc), Fin.sum_univ_castSucc]
    rfl

/-- Exact additive query-count formula for `QueryComplexity.OracleAlg.foldFin`. -/
theorem queries_foldFin_eq_sum (n : ℕ) (stepFn : R → Fin n → OracleAlg Q A R) (init : R)
    (O : ∀ q : Q, A q) :
    (foldFin n stepFn init).queries O =
      ∑ i : Fin n,
        (stepFn (Fin.foldl (i : ℕ)
          (fun acc (j : Fin (i : ℕ)) ↦
            (stepFn acc ⟨j, Nat.lt_trans j.isLt i.isLt⟩).run O) init) i).queries O := by
  induction n with
  | zero => simp only [foldFin_zero, queries_pure, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [foldFin_succ_last, queries_bind, run_foldFin,
      ih (fun acc i ↦ stepFn acc i.castSucc), Fin.sum_univ_castSucc]
    rfl

/-- Uniform per-iteration step bound for `QueryComplexity.OracleAlg.foldFin`: if every iteration
body takes at most $B$ steps against $O$, then `foldFin n stepFn init` takes at most $n \cdot B$
steps. -/
theorem steps_foldFin_le {n B : ℕ} {stepFn : R → Fin n → OracleAlg Q A R} {init : R}
    {O : ∀ q : Q, A q} (hB : ∀ acc i, (stepFn acc i).steps O ≤ B) :
    (foldFin n stepFn init).steps O ≤ n * B := by
  rw [steps_foldFin_eq_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hB _ i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]

/-- Uniform per-iteration query bound for `QueryComplexity.OracleAlg.foldFin`: if every iteration
body issues at most $B$ queries against $O$, then `foldFin n stepFn init` issues at most
$n \cdot B$ queries. -/
theorem queries_foldFin_le {n B : ℕ} {stepFn : R → Fin n → OracleAlg Q A R} {init : R}
    {O : ∀ q : Q, A q} (hB : ∀ acc i, (stepFn acc i).queries O ≤ B) :
    (foldFin n stepFn init).queries O ≤ n * B := by
  rw [queries_foldFin_eq_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hB _ i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]

/-- Execute a family of oracle sub-algorithms `body : (i : Fin n) → OracleAlg Q A (S i)` across
$i = 0, \dots, n - 1$ sequentially and assemble the resulting dependent tuple
`(i : Fin n) → S i`. -/
def forRange : {n : ℕ} → {S : Fin n → Type*} →
    ((i : Fin n) → OracleAlg Q A (S i)) → OracleAlg Q A ((i : Fin n) → S i)
  | 0, _, _ => .pure fun i ↦ i.elim0
  | _ + 1, _, body =>
    (body 0).bind fun head ↦
      (forRange (fun i ↦ body i.succ)).map (Fin.cons head)

/-- Definitional unfolding of `QueryComplexity.OracleAlg.forRange`. -/
lemma forRange_def {n : ℕ} {S : Fin n → Type*} (body : (i : Fin n) → OracleAlg Q A (S i)) :
    forRange body =
      match n, S, body with
      | 0, _, _ => .pure fun i ↦ i.elim0
      | _ + 1, _, body =>
        (body 0).bind fun head ↦
          (forRange (fun i ↦ body i.succ)).map (Fin.cons head) := by
  cases n <;> rfl

/-- Executing `QueryComplexity.OracleAlg.forRange` over `Fin 0` returns the empty tuple at zero
cost. -/
@[simp, grind =]
lemma forRange_zero {S : Fin 0 → Type*} (body : (i : Fin 0) → OracleAlg Q A (S i)) :
    forRange body = .pure fun i ↦ i.elim0 := rfl

/-- Recursive unrolling of `QueryComplexity.OracleAlg.forRange` on `Fin (n + 1)`. -/
@[simp, grind =]
lemma forRange_succ {n : ℕ} {S : Fin (n + 1) → Type*}
    (body : (i : Fin (n + 1)) → OracleAlg Q A (S i)) :
    forRange body =
      (body 0).bind fun head ↦
        (forRange (fun i : Fin n ↦ body i.succ)).map (Fin.cons head) := rfl

/-- Running `forRange body` against oracle $O$ evaluates each component `body i` against $O$. -/
@[simp, grind =]
theorem run_forRange {n : ℕ} {S : Fin n → Type*} (body : (i : Fin n) → OracleAlg Q A (S i))
    (O : ∀ q : Q, A q) :
    (forRange body).run O = fun i ↦ (body i).run O := by
  induction n with
  | zero =>
    funext i
    exact i.elim0
  | succ n ih =>
    funext i
    simp only [forRange_succ, run_bind, run_map, ih]
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Total step count of `forRange body` against oracle $O$ equals $\sum_{i \in \mathrm{Fin}\,n}
\mathrm{steps}(\mathrm{body}(i), O)$. -/
@[simp, grind =]
theorem steps_forRange {n : ℕ} {S : Fin n → Type*} (body : (i : Fin n) → OracleAlg Q A (S i))
    (O : ∀ q : Q, A q) :
    (forRange body).steps O = ∑ i : Fin n, (body i).steps O := by
  induction n with
  | zero => simp only [forRange_zero, steps_pure, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih => rw [forRange_succ, steps_bind, steps_map, ih, Fin.sum_univ_succ]

/-- Total query count of `forRange body` against oracle $O$ equals $\sum_{i \in \mathrm{Fin}\,n}
\mathrm{queries}(\mathrm{body}(i), O)$. -/
@[simp, grind =]
theorem queries_forRange {n : ℕ} {S : Fin n → Type*}
    (body : (i : Fin n) → OracleAlg Q A (S i)) (O : ∀ q : Q, A q) :
    (forRange body).queries O = ∑ i : Fin n, (body i).queries O := by
  induction n with
  | zero => simp only [forRange_zero, queries_pure, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih => rw [forRange_succ, queries_bind, queries_map, ih, Fin.sum_univ_succ]

/-- If every component `body i` takes at most $B$ steps against $O$, then `forRange body` takes at
most $n \cdot B$ steps. -/
theorem steps_forRange_le {n B : ℕ} {S : Fin n → Type*}
    {body : (i : Fin n) → OracleAlg Q A (S i)} {O : ∀ q : Q, A q}
    (hB : ∀ i, (body i).steps O ≤ B) :
    (forRange body).steps O ≤ n * B := by
  rw [steps_forRange]
  refine (Finset.sum_le_sum fun i _ ↦ hB i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]

/-- If every component `body i` issues at most $B$ queries against $O$, then `forRange body` issues
at most $n \cdot B$ queries. -/
theorem queries_forRange_le {n B : ℕ} {S : Fin n → Type*}
    {body : (i : Fin n) → OracleAlg Q A (S i)} {O : ∀ q : Q, A q}
    (hB : ∀ i, (body i).queries O ≤ B) :
    (forRange body).queries O ≤ n * B := by
  rw [queries_forRange]
  refine (Finset.sum_le_sum fun i _ ↦ hB i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]

end QueryComplexity.OracleAlg

end FiniteLoops

section WorstCaseBounds

namespace QueryComplexity.OracleAlg

variable {Q : Type*} {A : Q → Type*} {R S ι : Type*}

/-- Worst-case step-complexity bound predicate over an indexed family of oracles
`oracle : ι → (q : Q) → A q`: asserts that `alg.steps (oracle i) ≤ B` for every $i \in \iota$. -/
def HasStepBound (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) (B : ℕ) : Prop :=
  ∀ i : ι, alg.steps (oracle i) ≤ B

/-- Definitional equality for `QueryComplexity.OracleAlg.HasStepBound`. -/
lemma hasStepBound_def (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) (B : ℕ) :
    alg.HasStepBound oracle B = (∀ i : ι, alg.steps (oracle i) ≤ B) := rfl

/-- Unfolding characterization of `QueryComplexity.OracleAlg.HasStepBound`. -/
@[simp, grind =]
lemma hasStepBound_iff (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) (B : ℕ) :
    alg.HasStepBound oracle B ↔ ∀ i : ι, alg.steps (oracle i) ≤ B := Iff.rfl

/-- Worst-case query-complexity bound predicate over an indexed family of oracles
`oracle : ι → (q : Q) → A q`: asserts that `alg.queries (oracle i) ≤ B` for every $i \in \iota$. -/
def HasQueryBound (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) (B : ℕ) : Prop :=
  ∀ i : ι, alg.queries (oracle i) ≤ B

/-- Definitional equality for `QueryComplexity.OracleAlg.HasQueryBound`. -/
lemma hasQueryBound_def (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) (B : ℕ) :
    alg.HasQueryBound oracle B = (∀ i : ι, alg.queries (oracle i) ≤ B) := rfl

/-- Unfolding characterization of `QueryComplexity.OracleAlg.HasQueryBound`. -/
@[simp, grind =]
lemma hasQueryBound_iff (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) (B : ℕ) :
    alg.HasQueryBound oracle B ↔ ∀ i : ι, alg.queries (oracle i) ≤ B := Iff.rfl

/-- Any worst-case step bound `B` immediately implies the same worst-case query bound `B`. -/
theorem HasStepBound.hasQueryBound {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B : ℕ}
    (h : alg.HasStepBound oracle B) : alg.HasQueryBound oracle B :=
  fun i ↦ (alg.queries_le_steps (oracle i)).trans (h i)

/-- Monotonicity of `QueryComplexity.OracleAlg.HasStepBound` in the step budget. -/
theorem HasStepBound.mono {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B₁ B₂ : ℕ}
    (h : alg.HasStepBound oracle B₁) (hle : B₁ ≤ B₂) : alg.HasStepBound oracle B₂ :=
  fun i ↦ (h i).trans hle

/-- Monotonicity of `QueryComplexity.OracleAlg.HasQueryBound` in the query budget. -/
theorem HasQueryBound.mono {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B₁ B₂ : ℕ}
    (h : alg.HasQueryBound oracle B₁) (hle : B₁ ≤ B₂) : alg.HasQueryBound oracle B₂ :=
  fun i ↦ (h i).trans hle

/-- Adding `cost` bookkeeping steps shifts a worst-case step bound by `cost`. -/
theorem HasStepBound.addCost {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B : ℕ}
    (cost : ℕ) (h : alg.HasStepBound oracle B) :
    (alg.addCost cost).HasStepBound oracle (cost + B) :=
  fun i ↦ Nat.add_le_add_left (h i) cost

/-- Adding `cost` bookkeeping steps preserves any worst-case query bound. -/
theorem HasQueryBound.addCost {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B : ℕ}
    (cost : ℕ) (h : alg.HasQueryBound oracle B) :
    (alg.addCost cost).HasQueryBound oracle B := h

/-- Composition of worst-case step bounds across `QueryComplexity.OracleAlg.bind`. -/
theorem HasStepBound.bind {alg : OracleAlg Q A R} {k : R → OracleAlg Q A S}
    {oracle : ι → ∀ q : Q, A q} {B₁ B₂ : ℕ}
    (h₁ : alg.HasStepBound oracle B₁) (h₂ : ∀ r, (k r).HasStepBound oracle B₂) :
    (alg.bind k).HasStepBound oracle (B₁ + B₂) := by
  intro i
  rw [steps_bind]
  exact Nat.add_le_add (h₁ i) (h₂ (alg.run (oracle i)) i)

/-- Composition of worst-case query bounds across `QueryComplexity.OracleAlg.bind`. -/
theorem HasQueryBound.bind {alg : OracleAlg Q A R} {k : R → OracleAlg Q A S}
    {oracle : ι → ∀ q : Q, A q} {B₁ B₂ : ℕ}
    (h₁ : alg.HasQueryBound oracle B₁) (h₂ : ∀ r, (k r).HasQueryBound oracle B₂) :
    (alg.bind k).HasQueryBound oracle (B₁ + B₂) := by
  intro i
  rw [queries_bind]
  exact Nat.add_le_add (h₁ i) (h₂ (alg.run (oracle i)) i)

/-- Mapping with `extraCost` shifts a worst-case step bound by `extraCost`. -/
theorem HasStepBound.mapWithCost {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B : ℕ}
    (extraCost : ℕ) (f : R → S) (h : alg.HasStepBound oracle B) :
    (alg.mapWithCost extraCost f).HasStepBound oracle (B + extraCost) := by
  intro i
  rw [steps_mapWithCost]
  exact Nat.add_le_add_right (h i) extraCost

/-- Mapping with `extraCost` preserves any worst-case query bound. -/
theorem HasQueryBound.mapWithCost {alg : OracleAlg Q A R} {oracle : ι → ∀ q : Q, A q} {B : ℕ}
    (extraCost : ℕ) (f : R → S) (h : alg.HasQueryBound oracle B) :
    (alg.mapWithCost extraCost f).HasQueryBound oracle B := by
  intro i
  rw [queries_mapWithCost]
  exact h i

/-- Worst-case step bound for `QueryComplexity.OracleAlg.foldFin` from a uniform per-iteration step
bound. -/
theorem HasStepBound.foldFin {n B : ℕ} {stepFn : R → Fin n → OracleAlg Q A R} {init : R}
    {oracle : ι → ∀ q : Q, A q} (hB : ∀ acc j, (stepFn acc j).HasStepBound oracle B) :
    (OracleAlg.foldFin n stepFn init).HasStepBound oracle (n * B) :=
  fun i ↦ steps_foldFin_le fun acc j ↦ hB acc j i

/-- Worst-case query bound for `QueryComplexity.OracleAlg.foldFin` from a uniform per-iteration
query bound. -/
theorem HasQueryBound.foldFin {n B : ℕ} {stepFn : R → Fin n → OracleAlg Q A R} {init : R}
    {oracle : ι → ∀ q : Q, A q} (hB : ∀ acc j, (stepFn acc j).HasQueryBound oracle B) :
    (OracleAlg.foldFin n stepFn init).HasQueryBound oracle (n * B) :=
  fun i ↦ queries_foldFin_le fun acc j ↦ hB acc j i

/-- Worst-case step bound for `QueryComplexity.OracleAlg.forRange` from a uniform per-component
step bound. -/
theorem HasStepBound.forRange {n B : ℕ} {T : Fin n → Type*}
    {body : (j : Fin n) → OracleAlg Q A (T j)} {oracle : ι → ∀ q : Q, A q}
    (hB : ∀ j, (body j).HasStepBound oracle B) :
    (OracleAlg.forRange body).HasStepBound oracle (n * B) :=
  fun i ↦ steps_forRange_le fun j ↦ hB j i

/-- Worst-case query bound for `QueryComplexity.OracleAlg.forRange` from a uniform per-component
query bound. -/
theorem HasQueryBound.forRange {n B : ℕ} {T : Fin n → Type*}
    {body : (j : Fin n) → OracleAlg Q A (T j)} {oracle : ι → ∀ q : Q, A q}
    (hB : ∀ j, (body j).HasQueryBound oracle B) :
    (OracleAlg.forRange body).HasQueryBound oracle (n * B) :=
  fun i ↦ queries_forRange_le fun j ↦ hB j i

/-- Worst-case step complexity $\sup_{i \in \iota} \mathrm{steps}(\mathrm{alg}, O_i)$ over a finite
oracle index type $\iota$ (evaluating to $0$ when $\iota$ is empty, since $\bot = 0$ on `ℕ`). -/
def worstCaseSteps [Fintype ι] (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) : ℕ :=
  Finset.univ.sup fun i ↦ alg.steps (oracle i)

/-- Definitional equality for `QueryComplexity.OracleAlg.worstCaseSteps`. -/
lemma worstCaseSteps_def [Fintype ι] (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) :
    alg.worstCaseSteps oracle = Finset.univ.sup fun i ↦ alg.steps (oracle i) := rfl

/-- For every oracle index $i \in \iota$, `alg.steps (oracle i)` is at most
`alg.worstCaseSteps oracle`. -/
theorem steps_le_worstCaseSteps [Fintype ι] (alg : OracleAlg Q A R)
    (oracle : ι → ∀ q : Q, A q) (i : ι) :
    alg.steps (oracle i) ≤ alg.worstCaseSteps oracle :=
  Finset.le_sup (f := fun j ↦ alg.steps (oracle j)) (Finset.mem_univ i)

/-- Least-upper-bound characterization of `QueryComplexity.OracleAlg.worstCaseSteps`. -/
@[simp, grind =]
theorem worstCaseSteps_le_iff [Fintype ι] (alg : OracleAlg Q A R)
    (oracle : ι → ∀ q : Q, A q) (B : ℕ) :
    alg.worstCaseSteps oracle ≤ B ↔ alg.HasStepBound oracle B := by
  simp only [worstCaseSteps_def, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    hasStepBound_iff]

/-- Worst-case query complexity $\sup_{i \in \iota} \mathrm{queries}(\mathrm{alg}, O_i)$ over a
finite oracle index type $\iota$ (evaluating to $0$ when $\iota$ is empty). -/
def worstCaseQueries [Fintype ι] (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) : ℕ :=
  Finset.univ.sup fun i ↦ alg.queries (oracle i)

/-- Definitional equality for `QueryComplexity.OracleAlg.worstCaseQueries`. -/
lemma worstCaseQueries_def [Fintype ι] (alg : OracleAlg Q A R) (oracle : ι → ∀ q : Q, A q) :
    alg.worstCaseQueries oracle = Finset.univ.sup fun i ↦ alg.queries (oracle i) := rfl

/-- For every oracle index $i \in \iota$, `alg.queries (oracle i)` is at most
`alg.worstCaseQueries oracle`. -/
theorem queries_le_worstCaseQueries [Fintype ι] (alg : OracleAlg Q A R)
    (oracle : ι → ∀ q : Q, A q) (i : ι) :
    alg.queries (oracle i) ≤ alg.worstCaseQueries oracle :=
  Finset.le_sup (f := fun j ↦ alg.queries (oracle j)) (Finset.mem_univ i)

/-- Least-upper-bound characterization of `QueryComplexity.OracleAlg.worstCaseQueries`. -/
@[simp, grind =]
theorem worstCaseQueries_le_iff [Fintype ι] (alg : OracleAlg Q A R)
    (oracle : ι → ∀ q : Q, A q) (B : ℕ) :
    alg.worstCaseQueries oracle ≤ B ↔ alg.HasQueryBound oracle B := by
  simp only [worstCaseQueries_def, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    hasQueryBound_iff]

/-- Over any finite oracle family, worst-case query complexity is bounded above by worst-case step
complexity. -/
theorem worstCaseQueries_le_worstCaseSteps [Fintype ι] (alg : OracleAlg Q A R)
    (oracle : ι → ∀ q : Q, A q) :
    alg.worstCaseQueries oracle ≤ alg.worstCaseSteps oracle := by
  rw [worstCaseQueries_le_iff]
  exact ((worstCaseSteps_le_iff alg oracle _).mp le_rfl).hasQueryBound

/-- Non-vacuity witness for `QueryComplexity.OracleAlg.HasStepBound` on a nontrivial carrier. -/
theorem exists_hasStepBound :
    ∃ (alg : OracleAlg Bool (fun _ ↦ Bool) Bool) (oracle : (Bool → Bool) → Bool → Bool),
      alg.HasStepBound oracle 1 :=
  ⟨singleQuery true, id, fun _ ↦ le_rfl⟩

/-- Non-tautology witness for `QueryComplexity.OracleAlg.HasStepBound` on a nontrivial carrier. -/
theorem exists_not_hasStepBound :
    ∃ (alg : OracleAlg Bool (fun _ ↦ Bool) Bool) (oracle : (Bool → Bool) → Bool → Bool),
      ¬ alg.HasStepBound oracle 0 := by
  refine ⟨singleQuery true, id, fun h ↦ ?_⟩
  exact Nat.not_succ_le_zero 0 (h id)

/-- Non-vacuity witness for `QueryComplexity.OracleAlg.HasQueryBound` on a nontrivial carrier. -/
theorem exists_hasQueryBound :
    ∃ (alg : OracleAlg Bool (fun _ ↦ Bool) Bool) (oracle : (Bool → Bool) → Bool → Bool),
      alg.HasQueryBound oracle 1 :=
  ⟨singleQuery true, id, fun _ ↦ le_rfl⟩

/-- Non-tautology witness for `QueryComplexity.OracleAlg.HasQueryBound` on a nontrivial carrier. -/
theorem exists_not_hasQueryBound :
    ∃ (alg : OracleAlg Bool (fun _ ↦ Bool) Bool) (oracle : (Bool → Bool) → Bool → Bool),
      ¬ alg.HasQueryBound oracle 0 := by
  refine ⟨singleQuery true, id, fun h ↦ ?_⟩
  exact Nat.not_succ_le_zero 0 (h id)

end QueryComplexity.OracleAlg

end WorstCaseBounds

section DecisionTreeBridge

namespace QueryComplexity.OracleAlg

variable {Q : Type*} {B : Type*} {R : Type*}

/-- Canonical embedding of a homogeneous deterministic decision tree `QueryComplexity.DTree` into a
dependent-query step-counted oracle algorithm `OracleAlg Q (fun _ ↦ B) R` with zero non-query
bookkeeping steps. -/
def ofDTree : DTree Q B R → OracleAlg Q (fun _ ↦ B) R
  | .leaf o => .pure o
  | .node q k => .query q (fun b ↦ ofDTree (k b))

/-- Definitional unfolding of `QueryComplexity.OracleAlg.ofDTree`. -/
lemma ofDTree_def (T : DTree Q B R) :
    ofDTree T =
      match T with
      | .leaf o => .pure o
      | .node q k => .query q (fun b ↦ ofDTree (k b)) := by
  cases T <;> rfl

/-- Embedding a decision-tree leaf `QueryComplexity.DTree.leaf` at $o$ yields `.pure o`. -/
@[simp, grind =]
lemma ofDTree_leaf (o : R) :
    ofDTree (DTree.leaf o : DTree Q B R) = .pure o := rfl

/-- Embedding an internal decision-tree node `QueryComplexity.DTree.node` at $(q, k)$ yields a
dependent query node branching via `ofDTree ∘ k`. -/
@[simp, grind =]
lemma ofDTree_node (q : Q) (k : B → DTree Q B R) :
    ofDTree (DTree.node q k) = .query q (fun b ↦ ofDTree (k b)) := rfl

/-- Evaluating `ofDTree T` against a homogeneous oracle $O : Q \to B$ agrees with `T.eval O`. -/
@[simp, grind =]
theorem run_ofDTree (T : DTree Q B R) (O : Q → B) :
    (ofDTree T).run O = T.eval O := by
  induction T with
  | leaf o => rw [ofDTree_leaf, run_pure, DTree.eval_leaf]
  | node q k ih => rw [ofDTree_node, run_query, DTree.eval_node, ih (O q)]

/-- Because `ofDTree T` inserts zero `step` bookkeeping nodes, its total step count against $O$
equals the decision-tree path query cost `T.cost O`. -/
@[simp, grind =]
theorem steps_ofDTree (T : DTree Q B R) (O : Q → B) :
    (ofDTree T).steps O = T.cost O := by
  induction T with
  | leaf o => rw [ofDTree_leaf, steps_pure, DTree.cost_leaf]
  | node q k ih => rw [ofDTree_node, steps_query, DTree.cost_node, ih (O q)]

/-- The query count of `ofDTree T` against $O$ equals the decision-tree path query cost
`T.cost O`. -/
@[simp, grind =]
theorem queries_ofDTree (T : DTree Q B R) (O : Q → B) :
    (ofDTree T).queries O = T.cost O := by
  induction T with
  | leaf o => rw [ofDTree_leaf, queries_pure, DTree.cost_leaf]
  | node q k ih => rw [ofDTree_node, queries_query, DTree.cost_node, ih (O q)]

/-- Over a finite answer type $B$, the step count (and query count) of `ofDTree T` against any
oracle $O : Q \to B$ is bounded above by the tree depth `T.depth`. -/
theorem steps_ofDTree_le_depth [Fintype B] (T : DTree Q B R) (O : Q → B) :
    (ofDTree T).steps O ≤ T.depth := by
  induction T with
  | leaf o => rw [ofDTree_leaf, steps_pure, DTree.depth_leaf]
  | node q k ih =>
    rw [ofDTree_node, steps_query, DTree.depth_node]
    exact Nat.add_le_add_left
      ((ih (O q)).trans (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ (O q)))) 1

end QueryComplexity.OracleAlg

end DecisionTreeBridge
