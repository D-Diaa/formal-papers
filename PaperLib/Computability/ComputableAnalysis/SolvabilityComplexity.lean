module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Computational Problems, Oracle Algebraic Trees, and Solvability Complexity Index $1$

This module develops the foundational framework of the Solvability Complexity Index (SCI):

1. **Computational problems**: `PaperLib.Computability.ComputationalProblem`, bundling an
   instance domain $\Omega$, target space $\mathcal{M}$, real-valued oracle family
   $\Lambda = \{f_i : \Omega \to \mathbb{R}\}_{i \in \iota}$, and problem map
   $\Xi : \Omega \to \mathcal{M}$, plus `PaperLib.Computability.ComputationalProblem.toSetProblem`.
2. **Finite-depth oracle algebraic computation trees**: `PaperLib.Computability.AlgTree`,
   `PaperLib.Computability.RealAlgTree`, and `PaperLib.Computability.FinsetRealAlgTree`,
   supporting oracle queries, field operations ($+, -, \times, /$), square roots
   ($\sqrt{\cdot}$), rational constants, and order comparisons ($<$), together with finite
   queried-oracle localization.
3. **General halting oracle algebraic computation trees and sequential search**:
   `PaperLib.Computability.OracleAlgTree`, `PaperLib.Computability.OracleRealAlgTree`, and
   `PaperLib.Computability.OracleFinsetAlgTree`, supporting finite-tree embeddings, finite-query
   localization on halting inputs, and sequential error-threshold search
   (`PaperLib.Computability.OracleAlgTree.seqSearch`).
4. **Solvability complexity index $1$ ($\Delta_1^A$)**:
   `PaperLib.Computability.HasSolvabilityComplexityOne`, the error-control equivalence
   `PaperLib.Computability.hasSolvabilityComplexityOne_iff_exists_errorBound`, finite-query
   fooling barrier `PaperLib.Computability.not_hasSolvabilityComplexityOne_of_fooling`,
   empty/unbounded-target exclusions
   (`PaperLib.Computability.not_hasSolvabilityComplexityOne_of_problemMap_empty`,
   `PaperLib.Computability.not_hasSolvabilityComplexityOne_of_not_isBounded`), and benchmark
   problems (`PaperLib.Computability.pointEvalProblem`,
   `PaperLib.Computability.singleTrueProblem`).
-/

public section

noncomputable section

open scoped Topology

universe u v w

namespace PaperLib.Computability

/-! ### Computational problems -/

section ComputationalProblem

/-- A computational problem $(\Omega, \Lambda, \mathcal{M}, \Xi)$ consisting of an instance
domain $\Omega$, target space $\mathcal{M}$, oracle family
$\Lambda = \{f_i : \Omega \to \mathbb{R}\}_{i \in \iota}$, and problem map
$\Xi : \Omega \to \mathcal{M}$. -/
@[ext]
structure ComputationalProblem (Ω : Type u) (M : Type v) (ι : Type w) where
  /-- Family $\Lambda = \{f_i : \Omega \to \mathbb{R}\}_{i \in \iota}$ of oracle functions. -/
  evalFn : ι → Ω → ℝ
  /-- Problem map $\Xi : \Omega \to \mathcal{M}$ assigning the target solution to each instance. -/
  problemMap : Ω → M

variable {Ω M ι : Type*}

@[simp] theorem ComputationalProblem.mk_evalFn (f : ι → Ω → ℝ) (p : Ω → M) :
    ({ evalFn := f, problemMap := p } : ComputationalProblem Ω M ι).evalFn = f := rfl

@[simp] theorem ComputationalProblem.mk_problemMap (f : ι → Ω → ℝ) (p : Ω → M) :
    ({ evalFn := f, problemMap := p } : ComputationalProblem Ω M ι).problemMap = p := rfl

/-- The oracle function $i \mapsto f_i(\omega)$ associated with an instance $\omega \in \Omega$. -/
@[expose]
def ComputationalProblem.evalAt (P : ComputationalProblem Ω M ι) (ω : Ω) : ι → ℝ :=
  fun i ↦ P.evalFn i ω

@[simp, grind =]
theorem ComputationalProblem.evalAt_apply (P : ComputationalProblem Ω M ι) (ω : Ω) (i : ι) :
    P.evalAt ω i = P.evalFn i ω := rfl

/-- Converts a computational problem valued in nonempty compact subsets of $\mathbb{R}$ into a
set-valued computational problem over $\mathbb{R}$. -/
@[expose]
def ComputationalProblem.toSetProblem
    (P : ComputationalProblem Ω (TopologicalSpace.NonemptyCompacts ℝ) ι) :
    ComputationalProblem Ω (Set ℝ) ι where
  evalFn := P.evalFn
  problemMap ω := (P.problemMap ω : Set ℝ)

@[simp, grind =]
theorem ComputationalProblem.toSetProblem_evalFn
    (P : ComputationalProblem Ω (TopologicalSpace.NonemptyCompacts ℝ) ι) :
    P.toSetProblem.evalFn = P.evalFn := rfl

@[simp, grind =]
theorem ComputationalProblem.toSetProblem_problemMap
    (P : ComputationalProblem Ω (TopologicalSpace.NonemptyCompacts ℝ) ι) (ω : Ω) :
    P.toSetProblem.problemMap ω = (P.problemMap ω : Set ℝ) := rfl

end ComputationalProblem

/-! ### Finite-depth oracle algebraic computation trees -/

section FiniteTrees

/-- Finite-depth adaptive algebraic computation tree over oracle index type `ι` with `n` active
real registers and leaf output descriptor `α n`. -/
inductive AlgTree (ι : Type u) (α : ℕ → Type v) : ℕ → Type (max u v) where
  | leaf {n : ℕ} (out : α n) : AlgTree ι α n
  | oracle {n : ℕ} (q : ι) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | add {n : ℕ} (i j : Fin n) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | sub {n : ℕ} (i j : Fin n) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | mul {n : ℕ} (i j : Fin n) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | div {n : ℕ} (i j : Fin n) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | sqrt {n : ℕ} (i : Fin n) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | const {n : ℕ} (c : ℚ) (next : AlgTree ι α (n + 1)) : AlgTree ι α n
  | branch {n : ℕ} (i j : Fin n) (ltBranch geBranch : AlgTree ι α n) : AlgTree ι α n

/-- Finite-depth real-valued oracle algebraic computation tree with `n` initial registers. -/
abbrev RealAlgTree (ι : Type u) : ℕ → Type u := AlgTree ι Fin

/-- Finite-depth finite-set-valued oracle algebraic computation tree starting from `0` registers. -/
abbrev FinsetRealAlgTree (ι : Type u) : Type u := AlgTree ι (fun n ↦ List (Fin n)) 0

variable {ι : Type*} {α : ℕ → Type*} {β : Type*}

/-- Evaluates a finite-depth `AlgTree` on oracle `f : ι → ℝ` and register bank `reg : Fin n → ℝ`
using leaf post-processor `post`. -/
@[expose, simp]
def AlgTree.evalWith (post : ∀ {m : ℕ}, (Fin m → ℝ) → α m → β) :
    {n : ℕ} → AlgTree ι α n → (ι → ℝ) → (Fin n → ℝ) → β
  | _, .leaf out, _, reg => post reg out
  | _, .oracle q next, f, reg => next.evalWith post f (Fin.snoc reg (f q))
  | _, .add i j next, f, reg => next.evalWith post f (Fin.snoc reg (reg i + reg j))
  | _, .sub i j next, f, reg => next.evalWith post f (Fin.snoc reg (reg i - reg j))
  | _, .mul i j next, f, reg => next.evalWith post f (Fin.snoc reg (reg i * reg j))
  | _, .div i j next, f, reg => next.evalWith post f (Fin.snoc reg (reg i / reg j))
  | _, .sqrt i next, f, reg => next.evalWith post f (Fin.snoc reg (Real.sqrt (reg i)))
  | _, .const c next, f, reg => next.evalWith post f (Fin.snoc reg (c : ℝ))
  | _, .branch i j ltB geB, f, reg =>
      if reg i < reg j then ltB.evalWith post f reg else geB.evalWith post f reg

/-- List of oracle indices queried along the execution path of a finite-depth `AlgTree`. -/
@[expose, simp]
def AlgTree.queriedOracleList :
    {n : ℕ} → AlgTree ι α n → (ι → ℝ) → (Fin n → ℝ) → List ι
  | _, .leaf _, _, _ => []
  | _, .oracle q next, f, reg => q :: next.queriedOracleList f (Fin.snoc reg (f q))
  | _, .add i j next, f, reg => next.queriedOracleList f (Fin.snoc reg (reg i + reg j))
  | _, .sub i j next, f, reg => next.queriedOracleList f (Fin.snoc reg (reg i - reg j))
  | _, .mul i j next, f, reg => next.queriedOracleList f (Fin.snoc reg (reg i * reg j))
  | _, .div i j next, f, reg => next.queriedOracleList f (Fin.snoc reg (reg i / reg j))
  | _, .sqrt i next, f, reg => next.queriedOracleList f (Fin.snoc reg (Real.sqrt (reg i)))
  | _, .const c next, f, reg => next.queriedOracleList f (Fin.snoc reg (c : ℝ))
  | _, .branch i j ltB geB, f, reg =>
      if reg i < reg j then ltB.queriedOracleList f reg else geB.queriedOracleList f reg

/-- Finite set of oracle indices queried along the execution path of a finite-depth `AlgTree`. -/
@[expose]
def AlgTree.queriedOracles [DecidableEq ι] {n : ℕ}
    (t : AlgTree ι α n) (f : ι → ℝ) (reg : Fin n → ℝ) : Finset ι :=
  (t.queriedOracleList f reg).toFinset

@[simp] theorem AlgTree.queriedOracles_leaf [DecidableEq ι] {n : ℕ}
    (out : α n) (f : ι → ℝ) (reg : Fin n → ℝ) :
    (AlgTree.leaf out : AlgTree ι α n).queriedOracles f reg = ∅ := rfl

@[simp] theorem AlgTree.queriedOracles_oracle [DecidableEq ι] {n : ℕ}
    (q : ι) (next : AlgTree ι α (n + 1)) (f : ι → ℝ) (reg : Fin n → ℝ) :
    (AlgTree.oracle q next).queriedOracles f reg =
      insert q (next.queriedOracles f (Fin.snoc reg (f q))) := by
  simp [AlgTree.queriedOracles]

/-- If two oracles agree on all queries along the execution path of `t`, they trace the exact same
queried-oracle list and evaluated output. -/
theorem AlgTree.evalWith_and_queriedOracleList_eq_of_eqOn
    (post : ∀ {m : ℕ}, (Fin m → ℝ) → α m → β) :
    ∀ {n : ℕ} (t : AlgTree ι α n) (f g : ι → ℝ) (reg : Fin n → ℝ),
      (∀ q ∈ t.queriedOracleList f reg, g q = f q) →
      t.queriedOracleList g reg = t.queriedOracleList f reg ∧
        t.evalWith post g reg = t.evalWith post f reg
  | _, .leaf _, _, _, _, _ => ⟨rfl, rfl⟩
  | _, .oracle q next, f, g, reg, hfg => by
      have hq : g q = f q := hfg q (by simp)
      obtain ⟨hql, hev⟩ := next.evalWith_and_queriedOracleList_eq_of_eqOn post f g
        (Fin.snoc reg (f q)) fun x hx ↦ hfg x (by simp [hx])
      exact ⟨by simp [hq, hql], by simp [hq, hev]⟩
  | _, .add i j next, f, g, reg, hfg =>
      next.evalWith_and_queriedOracleList_eq_of_eqOn post f g (Fin.snoc reg (reg i + reg j)) hfg
  | _, .sub i j next, f, g, reg, hfg =>
      next.evalWith_and_queriedOracleList_eq_of_eqOn post f g (Fin.snoc reg (reg i - reg j)) hfg
  | _, .mul i j next, f, g, reg, hfg =>
      next.evalWith_and_queriedOracleList_eq_of_eqOn post f g (Fin.snoc reg (reg i * reg j)) hfg
  | _, .div i j next, f, g, reg, hfg =>
      next.evalWith_and_queriedOracleList_eq_of_eqOn post f g (Fin.snoc reg (reg i / reg j)) hfg
  | _, .sqrt i next, f, g, reg, hfg =>
      next.evalWith_and_queriedOracleList_eq_of_eqOn post f g (Fin.snoc reg (Real.sqrt (reg i))) hfg
  | _, .const c next, f, g, reg, hfg =>
      next.evalWith_and_queriedOracleList_eq_of_eqOn post f g (Fin.snoc reg (c : ℝ)) hfg
  | _, .branch i j ltB geB, f, g, reg, hfg => by
      simp only [queriedOracleList, evalWith] at hfg ⊢
      split_ifs at hfg ⊢
      · exact ltB.evalWith_and_queriedOracleList_eq_of_eqOn post f g reg hfg
      · exact geB.evalWith_and_queriedOracleList_eq_of_eqOn post f g reg hfg

/-- Evaluates a `RealAlgTree ι n` starting from register bank `reg : Fin n → ℝ`. -/
@[expose, simp]
def RealAlgTree.evalFrom {n : ℕ} (t : RealAlgTree ι n) (f : ι → ℝ) (reg : Fin n → ℝ) : ℝ :=
  t.evalWith (fun r idx ↦ r idx) f reg

/-- Evaluates a closed `RealAlgTree ι 0` on oracle `f : ι → ℝ`. -/
@[expose, simp]
def RealAlgTree.eval (t : RealAlgTree ι 0) (f : ι → ℝ) : ℝ :=
  t.evalFrom f (fun i ↦ Fin.elim0 i)

/-- Finite set of oracle indices queried by a closed `RealAlgTree ι 0` on oracle `f`. -/
@[expose]
def RealAlgTree.queriedOracles [DecidableEq ι] (t : RealAlgTree ι 0) (f : ι → ℝ) : Finset ι :=
  AlgTree.queriedOracles t f (fun i ↦ Fin.elim0 i)

/-- Localization for `RealAlgTree`. -/
theorem RealAlgTree.eval_eq_of_eqOn_queriedOracles [DecidableEq ι]
    (t : RealAlgTree ι 0) {f g : ι → ℝ}
    (hfg : ∀ q ∈ RealAlgTree.queriedOracles t f, g q = f q) :
    RealAlgTree.queriedOracles t g = RealAlgTree.queriedOracles t f ∧
      RealAlgTree.eval t g = RealAlgTree.eval t f := by
  obtain ⟨hql, hev⟩ := t.evalWith_and_queriedOracleList_eq_of_eqOn (fun r idx ↦ r idx)
    f g (fun i ↦ Fin.elim0 i) fun q hq ↦ hfg q ((List.mem_toFinset).2 hq)
  exact ⟨by simp [RealAlgTree.queriedOracles, AlgTree.queriedOracles, hql], hev⟩

/-- Evaluates a `FinsetRealAlgTree ι` on oracle `f : ι → ℝ`, producing a finite set of reals. -/
@[expose, simp]
def FinsetRealAlgTree.evalFinset (t : FinsetRealAlgTree ι) (f : ι → ℝ) : Finset ℝ :=
  t.evalWith (fun r idxs ↦ (idxs.map r).toFinset) f (fun i ↦ Fin.elim0 i)

/-- Finite set of oracle indices queried by a `FinsetRealAlgTree ι` on oracle `f`. -/
@[expose]
def FinsetRealAlgTree.queriedOracles [DecidableEq ι]
    (t : FinsetRealAlgTree ι) (f : ι → ℝ) : Finset ι :=
  AlgTree.queriedOracles t f (fun i ↦ Fin.elim0 i)

/-- Localization for `FinsetRealAlgTree`. -/
theorem FinsetRealAlgTree.evalFinset_eq_of_eqOn_queriedOracles [DecidableEq ι]
    (t : FinsetRealAlgTree ι) {f g : ι → ℝ}
    (hfg : ∀ q ∈ FinsetRealAlgTree.queriedOracles t f, g q = f q) :
    FinsetRealAlgTree.queriedOracles t g = FinsetRealAlgTree.queriedOracles t f ∧
      FinsetRealAlgTree.evalFinset t g = FinsetRealAlgTree.evalFinset t f := by
  obtain ⟨hql, hev⟩ := t.evalWith_and_queriedOracleList_eq_of_eqOn
    (fun r idxs ↦ (idxs.map r).toFinset) f g (fun i ↦ Fin.elim0 i)
    fun q hq ↦ hfg q ((List.mem_toFinset).2 hq)
  exact ⟨by simp [FinsetRealAlgTree.queriedOracles, AlgTree.queriedOracles, hql], hev⟩

end FiniteTrees

/-! ### General halting oracle algebraic computation trees and sequential search -/

section GeneralTrees

/-- Single operation executed at a node of a general oracle algebraic computation tree. -/
inductive AlgStep (ι : Type u) (α : Type v) : Type (max u v) where
  | leaf (out : α) : AlgStep ι α
  | oracle (q : ι) : AlgStep ι α
  | add (i j : ℕ) : AlgStep ι α
  | sub (i j : ℕ) : AlgStep ι α
  | mul (i j : ℕ) : AlgStep ι α
  | div (i j : ℕ) : AlgStep ι α
  | sqrt (i : ℕ) : AlgStep ι α
  | const (c : ℚ) : AlgStep ι α
  | branch (i j : ℕ) : AlgStep ι α

/-- General halting adaptive oracle algebraic computation tree represented as an explicit
state machine executing `AlgStep` operations on a real register bank. -/
structure OracleAlgTree (ι : Type u) (α : Type v) : Type (max (u + 1) v) where
  /-- Control state type of the computation tree. -/
  State : Type u
  /-- Initial root control state. -/
  init : State
  /-- Transition function yielding the operation and left/right successor states. -/
  step : State → AlgStep ι α × State × State

/-- General real-valued oracle algebraic computation tree returning a register index `ℕ`. -/
abbrev OracleRealAlgTree (ι : Type u) : Type (u + 1) := OracleAlgTree ι ℕ

/-- General finite-set-valued oracle algebraic computation tree returning register indices. -/
abbrev OracleFinsetAlgTree (ι : Type u) : Type (u + 1) := OracleAlgTree ι (List ℕ)

/-- Result of a halting execution of an `OracleAlgTree`. -/
structure ExecOutcome (ι : Type u) (α : Type v) : Type (max u v) where
  /-- Leaf descriptor emitted upon halting. -/
  out : α
  /-- Real register bank values at termination. -/
  regs : List ℝ
  /-- Oracle indices queried along the execution path. -/
  queried : List ι

variable {ι α : Type*}

private def AlgStep.isPush : AlgStep ι α → Bool
  | .leaf _ => false | .branch _ _ => false | _ => true

private def AlgStep.pushVal (op : AlgStep ι α) (f : ι → ℝ) (regs : List ℝ) : ℝ :=
  match op with
  | .oracle q => f q
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .sub i j => regs.getD i 0 - regs.getD j 0
  | .mul i j => regs.getD i 0 * regs.getD j 0
  | .div i j => regs.getD i 0 / regs.getD j 0
  | .sqrt i => Real.sqrt (regs.getD i 0)
  | .const c => (c : ℝ)
  | _ => 0

private def AlgStep.prependQuery (op : AlgStep ι α) (queried : List ι) : List ι :=
  match op with | .oracle q => q :: queried | _ => queried

/-- Single-step state transition of an `OracleAlgTree` on oracle `f : ι → ℝ`. -/
def OracleAlgTree.stepState (t : OracleAlgTree ι α) (f : ι → ℝ) :
    t.State × List ℝ × List ι → Sum (ExecOutcome ι α) (t.State × List ℝ × List ι)
  | (s, regs, queried) =>
      let (op, s₁, s₂) := t.step s
      match op with
      | .leaf out => Sum.inl ⟨out, regs, queried⟩
      | .branch i j => Sum.inr (if regs.getD i 0 < regs.getD j 0 then s₁ else s₂, regs, queried)
      | _ => Sum.inr (s₁, regs ++ [op.pushVal f regs], op.prependQuery queried)

private theorem stepState_of_isPush (t : OracleAlgTree ι α) (f : ι → ℝ)
    (s : t.State) (regs : List ℝ) (queried : List ι) (hpush : (t.step s).1.isPush = true) :
    t.stepState f (s, regs, queried) =
      Sum.inr ((t.step s).2.1, regs ++ [(t.step s).1.pushVal f regs],
        (t.step s).1.prependQuery queried) := by
  rcases h : t.step s with ⟨op, s₁, s₂⟩
  cases op <;> simp_all [AlgStep.isPush, OracleAlgTree.stepState]

private theorem stepState_of_leaf (t : OracleAlgTree ι α) (f : ι → ℝ)
    {s s₁ s₂ : t.State} {out : α} (regs : List ℝ) (queried : List ι)
    (h : t.step s = (.leaf out, s₁, s₂)) :
    t.stepState f (s, regs, queried) = Sum.inl ⟨out, regs, queried⟩ := by
  simp [OracleAlgTree.stepState, h]

private theorem stepState_of_branch (t : OracleAlgTree ι α) (f : ι → ℝ)
    {s s₁ s₂ : t.State} {i j : ℕ} (regs : List ℝ) (queried : List ι)
    (h : t.step s = (.branch i j, s₁, s₂)) :
    t.stepState f (s, regs, queried) =
      Sum.inr (if regs.getD i 0 < regs.getD j 0 then s₁ else s₂, regs, queried) := by
  simp [OracleAlgTree.stepState, h]

/-- Runs an `OracleAlgTree` for `k` steps from initial state `st`. -/
def OracleAlgTree.execFrom (t : OracleAlgTree ι α) (f : ι → ℝ) (k : ℕ)
    (st : t.State × List ℝ × List ι) : Sum (ExecOutcome ι α) (t.State × List ℝ × List ι) :=
  (Sum.elim Sum.inl (t.stepState f))^[k] (Sum.inr st)

/-- Runs an `OracleAlgTree` for `k` steps from its initial root state `(t.init, [], [])`. -/
def OracleAlgTree.exec (t : OracleAlgTree ι α) (f : ι → ℝ) (k : ℕ) :
    Sum (ExecOutcome ι α) (t.State × List ℝ × List ι) :=
  t.execFrom f k (t.init, [], [])

private theorem execFrom_add (t : OracleAlgTree ι α) (f : ι → ℝ)
    (a b : ℕ) (st st' : t.State × List ℝ × List ι) (hb : t.execFrom f b st = Sum.inr st') :
    t.execFrom f (a + b) st = t.execFrom f a st' := by
  rw [OracleAlgTree.execFrom, Function.iterate_add_apply]
  change (Sum.elim Sum.inl (t.stepState f))^[a] (t.execFrom f b st) = _
  rw [hb]; rfl

private theorem iterate_sum_inl_left {A B : Type*} (g : B → Sum A B) (a : A) :
    ∀ k : ℕ, (Sum.elim Sum.inl g)^[k] (Sum.inl a) = Sum.inl a
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply]; exact iterate_sum_inl_left g a k

private theorem execFrom_succ_inl (t : OracleAlgTree ι α) (f : ι → ℝ) (k : ℕ)
    (st : t.State × List ℝ × List ι) {res : ExecOutcome ι α}
    (h : t.stepState f st = Sum.inl res) :
    t.execFrom f (k + 1) st = Sum.inl res := by
  rw [OracleAlgTree.execFrom, Function.iterate_succ_apply, Sum.elim_inr, h]
  exact iterate_sum_inl_left (t.stepState f) res k

private theorem execFrom_succ_inr (t : OracleAlgTree ι α) (f : ι → ℝ) (k : ℕ)
    (st st' : t.State × List ℝ × List ι)
    (h : t.stepState f st = Sum.inr st') :
    t.execFrom f (k + 1) st = t.execFrom f k st' := by
  rw [OracleAlgTree.execFrom, Function.iterate_succ_apply, Sum.elim_inr, h, OracleAlgTree.execFrom]

private theorem iterate_sum_unique {A B : Type*} (g : B → Sum A B) (x : Sum A B) {a₁ a₂ : A}
    {k₁ k₂ : ℕ} (h₁ : (Sum.elim Sum.inl g)^[k₁] x = Sum.inl a₁)
    (h₂ : (Sum.elim Sum.inl g)^[k₂] x = Sum.inl a₂) : a₁ = a₂ := by
  have mono : ∀ {m n : ℕ} {a : A}, m ≤ n →
      (Sum.elim Sum.inl g)^[m] x = Sum.inl a → (Sum.elim Sum.inl g)^[n] x = Sum.inl a := by
    intro m n a hmn hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_comm, Function.iterate_add_apply, hm]; exact iterate_sum_inl_left g a d
  have h1' := mono (le_max_left k₁ k₂) h₁
  have h2' := mono (le_max_right k₁ k₂) h₂
  rw [h1'] at h2'; exact Sum.inl.inj h2'

/-- Predicate asserting that `t` halts in finitely many steps on oracle input `f : ι → ℝ`. -/
def OracleAlgTree.HaltsOn (t : OracleAlgTree ι α) (f : ι → ℝ) : Prop :=
  ∃ (k : ℕ) (res : ExecOutcome ι α), t.exec f k = Sum.inl res

/-- Outcome of a halting execution of `t` on `f` (arbitrary when `¬ t.HaltsOn f`). -/
def OracleAlgTree.outcome [Nonempty α] (t : OracleAlgTree ι α) (f : ι → ℝ) :
    ExecOutcome ι α := by
  classical
  have : Nonempty (ExecOutcome ι α) := ⟨⟨Classical.arbitrary α, [], []⟩⟩
  exact Classical.epsilon fun res ↦ ∃ k : ℕ, t.exec f k = Sum.inl res

/-- If `t.exec f k = Sum.inl res`, then `t.HaltsOn f` and `t.outcome f = res`. -/
theorem OracleAlgTree.outcome_eq_of_exec_eq_some [Nonempty α] {t : OracleAlgTree ι α}
    {f : ι → ℝ} {k : ℕ} {res : ExecOutcome ι α} (h : t.exec f k = Sum.inl res) :
    t.HaltsOn f ∧ t.outcome f = res := by
  refine ⟨⟨k, res, h⟩, ?_⟩
  classical
  have : Nonempty (ExecOutcome ι α) := ⟨res⟩
  obtain ⟨m, hm⟩ := Classical.epsilon_spec (p := fun r ↦ ∃ m, t.exec f m = Sum.inl r) ⟨res, k, h⟩
  have hm' : t.exec f m = Sum.inl (t.outcome f) := hm
  exact iterate_sum_unique (t.stepState f) (Sum.inr (t.init, [], [])) hm' h

/-- If `t.HaltsOn f`, then `t.exec f k = Sum.inl (t.outcome f)` for some `k`. -/
theorem OracleAlgTree.exec_eq_some_outcome [Nonempty α] {t : OracleAlgTree ι α}
    {f : ι → ℝ} (h : t.HaltsOn f) : ∃ k : ℕ, t.exec f k = Sum.inl (t.outcome f) := by
  classical
  have : Nonempty (ExecOutcome ι α) := ⟨⟨Classical.arbitrary α, [], []⟩⟩
  obtain ⟨k, res, hk⟩ := h
  exact Classical.epsilon_spec (p := fun r ↦ ∃ m, t.exec f m = Sum.inl r) ⟨res, k, hk⟩

/-- Finite set of oracle indices queried by `t` on halting oracle `f`. -/
def OracleAlgTree.queriedOracles [DecidableEq ι] [Nonempty α]
    (t : OracleAlgTree ι α) (f : ι → ℝ) : Finset ι :=
  (t.outcome f).queried.toFinset

/-- Evaluates a halting `OracleRealAlgTree ι` on oracle `f : ι → ℝ`. -/
def OracleRealAlgTree.eval (t : OracleRealAlgTree ι) (f : ι → ℝ) : ℝ :=
  (t.outcome f).regs.getD (t.outcome f).out 0

/-- Evaluates a halting `OracleFinsetAlgTree ι` on oracle `f : ι → ℝ`. -/
def OracleFinsetAlgTree.evalFinset (t : OracleFinsetAlgTree ι) (f : ι → ℝ) : Finset ℝ :=
  ((t.outcome f).out.map fun i ↦ (t.outcome f).regs.getD i 0).toFinset

private theorem queried_subset_of_execFrom {t : OracleAlgTree ι α} {f : ι → ℝ} :
    ∀ (k : ℕ) (s : t.State) (regs : List ℝ) (queried : List ι) {res : ExecOutcome ι α},
      t.execFrom f k (s, regs, queried) = Sum.inl res → ∀ q ∈ queried, q ∈ res.queried
  | 0, _, _, _, _, h => by simp [OracleAlgTree.execFrom] at h
  | k + 1, s, regs, queried, res, h => by
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply] at h
      rcases hstep : t.step s with ⟨op, s₁, s₂⟩
      cases op with
      | leaf out =>
          simp only [OracleAlgTree.stepState, hstep, Sum.elim_inr, iterate_sum_inl_left] at h
          cases h; exact fun _ hq ↦ hq
      | branch i j =>
          simp only [OracleAlgTree.stepState, hstep, Sum.elim_inr] at h
          exact queried_subset_of_execFrom k _ _ _ h
      | oracle q =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.prependQuery, Sum.elim_inr] at h
          exact fun x hx ↦ queried_subset_of_execFrom k _ _ _ h x (List.mem_cons_of_mem q hx)
      | _ =>
          have hpush : (t.step s).1.isPush = true := by simp [hstep, AlgStep.isPush]
          simp only [Sum.elim_inr, stepState_of_isPush t f s regs queried hpush] at h
          have hpq : (t.step s).1.prependQuery queried = queried := by rw [hstep]; rfl
          rw [hpq] at h
          exact queried_subset_of_execFrom k _ _ _ h

private theorem execFrom_eq_of_eqOn {t : OracleAlgTree ι α} {f g : ι → ℝ} :
    ∀ (k : ℕ) (s : t.State) (regs : List ℝ) (queried : List ι) {res : ExecOutcome ι α},
      t.execFrom f k (s, regs, queried) = Sum.inl res →
      (∀ q ∈ res.queried, g q = f q) →
      t.execFrom g k (s, regs, queried) = Sum.inl res
  | 0, _, _, _, _, h, _ => by simp [OracleAlgTree.execFrom] at h
  | k + 1, s, regs, queried, res, h, hfg => by
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply] at h ⊢
      rcases hstep : t.step s with ⟨op, s₁, s₂⟩
      cases op with
      | leaf out =>
          simp only [OracleAlgTree.stepState, hstep, Sum.elim_inr, iterate_sum_inl_left] at h ⊢
          exact h
      | branch i j =>
          simp only [OracleAlgTree.stepState, hstep, Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | oracle q =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          rw [hfg q (queried_subset_of_execFrom k _ _ _ h q List.mem_cons_self)]
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | add i j =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | sub i j =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | mul i j =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | div i j =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | sqrt i =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg
      | const c =>
          simp only [OracleAlgTree.stepState, hstep, AlgStep.pushVal, AlgStep.prependQuery,
            Sum.elim_inr] at h ⊢
          exact execFrom_eq_of_eqOn k _ _ _ h hfg

/-- Localization for `OracleAlgTree`. -/
theorem OracleAlgTree.outcome_eq_of_eqOn_queriedOracles [DecidableEq ι] [Nonempty α]
    (t : OracleAlgTree ι α) {f g : ι → ℝ}
    (hf : t.HaltsOn f) (hfg : ∀ q ∈ t.queriedOracles f, g q = f q) :
    t.HaltsOn g ∧ t.outcome g = t.outcome f := by
  obtain ⟨k, hk⟩ := t.exec_eq_some_outcome hf
  exact OracleAlgTree.outcome_eq_of_exec_eq_some
    (execFrom_eq_of_eqOn k t.init [] [] hk fun q hq ↦ hfg q ((List.mem_toFinset).2 hq))

/-- Localization for `OracleFinsetAlgTree`. -/
theorem OracleFinsetAlgTree.evalFinset_eq_of_eqOn_queriedOracles [DecidableEq ι]
    (t : OracleFinsetAlgTree ι) {f g : ι → ℝ}
    (hf : t.HaltsOn f) (hfg : ∀ q ∈ t.queriedOracles f, g q = f q) :
    t.HaltsOn g ∧ t.queriedOracles g = t.queriedOracles f ∧ t.evalFinset g = t.evalFinset f := by
  obtain ⟨hg, hout⟩ := t.outcome_eq_of_eqOn_queriedOracles hf hfg
  exact ⟨hg, by simp [OracleAlgTree.queriedOracles, hout],
    by simp [OracleFinsetAlgTree.evalFinset, hout]⟩

/-! #### Embedding finite-depth `AlgTree` into general `OracleAlgTree` -/

private def AlgTree.toOracleAlgTree {ι : Type u} {α : ℕ → Type} {β : Type*}
    (outMap : ∀ {m : ℕ}, α m → β) (initTree : Σ m : ℕ, AlgTree ι α m) :
    OracleAlgTree ι β where
  State := Σ m : ℕ, AlgTree ι α m
  init := initTree
  step
    | st@⟨_, .leaf out⟩ => (.leaf (outMap out), st, st)
    | ⟨_, .oracle q next⟩ => (.oracle q, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .add i j next⟩ => (.add i j, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .sub i j next⟩ => (.sub i j, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .mul i j next⟩ => (.mul i j, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .div i j next⟩ => (.div i j, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .sqrt i next⟩ => (.sqrt i, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .const c next⟩ => (.const c, ⟨_, next⟩, ⟨_, next⟩)
    | ⟨_, .branch i j ltB geB⟩ => (.branch i j, ⟨_, ltB⟩, ⟨_, geB⟩)

private theorem list_ofFn_snoc {n : ℕ} (reg : Fin n → ℝ) (x : ℝ) :
    List.ofFn (Fin.snoc reg x) = List.ofFn reg ++ [x] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _; simp only [List.length_ofFn] at hi₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hi | hi_eq
    · have h1 : (⟨i, hi₁⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
      rw [List.getElem_ofFn, h1, Fin.snoc_castSucc,
        List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
    · have h1 : (⟨i, hi₁⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hi_eq
      rw [List.getElem_ofFn, h1, Fin.snoc_last, List.getElem_append_right (by simp [hi_eq])]
      simp [hi_eq]

private theorem getD_list_ofFn {n : ℕ} (reg : Fin n → ℝ) (i : Fin n) :
    (List.ofFn reg).getD (i : ℕ) 0 = reg i := by
  simp [List.getD_eq_getElem?_getD]

private theorem execFrom_algTree {ι : Type u} {α : ℕ → Type} {β γ : Type*}
    (outMap : ∀ {m : ℕ}, α m → β) (post : ∀ {m : ℕ}, (Fin m → ℝ) → α m → γ)
    (evalOut : β → List ℝ → γ)
    (heval : ∀ {m : ℕ} (reg : Fin m → ℝ) (out : α m),
      evalOut (outMap out) (List.ofFn reg) = post reg out)
    (initTree : Σ m : ℕ, AlgTree ι α m) (f : ι → ℝ) :
    ∀ {n : ℕ} (t : AlgTree ι α n) (reg : Fin n → ℝ) (queried : List ι),
      ∃ (k : ℕ) (res : ExecOutcome ι β),
        (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
          (⟨n, t⟩, List.ofFn reg, queried) = Sum.inl res ∧
        evalOut res.out res.regs = t.evalWith post f reg
  | n, .leaf out, reg, queried => ⟨1, ⟨outMap out, List.ofFn reg, queried⟩, rfl, heval reg out⟩
  | n, .oracle q next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (f q)) (q :: queried)
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [f q], q :: queried) = Sum.inl res
      rwa [← list_ofFn_snoc]
  | n, .add i j next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (reg i + reg j)) queried
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [(List.ofFn reg).getD i 0 + (List.ofFn reg).getD j 0],
          queried) = Sum.inl res
      rwa [getD_list_ofFn, getD_list_ofFn, ← list_ofFn_snoc]
  | n, .sub i j next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (reg i - reg j)) queried
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [(List.ofFn reg).getD i 0 - (List.ofFn reg).getD j 0],
          queried) = Sum.inl res
      rwa [getD_list_ofFn, getD_list_ofFn, ← list_ofFn_snoc]
  | n, .mul i j next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (reg i * reg j)) queried
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [(List.ofFn reg).getD i 0 * (List.ofFn reg).getD j 0],
          queried) = Sum.inl res
      rwa [getD_list_ofFn, getD_list_ofFn, ← list_ofFn_snoc]
  | n, .div i j next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (reg i / reg j)) queried
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [(List.ofFn reg).getD i 0 / (List.ofFn reg).getD j 0],
          queried) = Sum.inl res
      rwa [getD_list_ofFn, getD_list_ofFn, ← list_ofFn_snoc]
  | n, .sqrt i next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (Real.sqrt (reg i))) queried
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [Real.sqrt ((List.ofFn reg).getD i 0)], queried) =
          Sum.inl res
      rwa [getD_list_ofFn, ← list_ofFn_snoc]
  | n, .const c next, reg, queried => by
      obtain ⟨k, res, hk, hev⟩ := execFrom_algTree outMap post evalOut heval initTree f next
        (Fin.snoc reg (c : ℝ)) queried
      refine ⟨k + 1, res, ?_, hev⟩
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
      change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
        (⟨n + 1, next⟩, List.ofFn reg ++ [(c : ℝ)], queried) = Sum.inl res
      rwa [← list_ofFn_snoc]
  | n, .branch i j ltB geB, reg, queried => by
      by_cases hlt : reg i < reg j
      · obtain ⟨k, res, hk, hev⟩ :=
          execFrom_algTree outMap post evalOut heval initTree f ltB reg queried
        refine ⟨k + 1, res, ?_, by simpa [hlt] using hev⟩
        rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
        change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
          (if (List.ofFn reg).getD i 0 < (List.ofFn reg).getD j 0
            then ⟨n, ltB⟩ else ⟨n, geB⟩, List.ofFn reg, queried) = Sum.inl res
        rw [getD_list_ofFn, getD_list_ofFn]; simp only [hlt, ↓reduceIte]; exact hk
      · obtain ⟨k, res, hk, hev⟩ :=
          execFrom_algTree outMap post evalOut heval initTree f geB reg queried
        refine ⟨k + 1, res, ?_, by simpa [hlt] using hev⟩
        rw [OracleAlgTree.execFrom, Function.iterate_succ_apply]
        change (AlgTree.toOracleAlgTree outMap initTree).execFrom f k
          (if (List.ofFn reg).getD i 0 < (List.ofFn reg).getD j 0
            then ⟨n, ltB⟩ else ⟨n, geB⟩, List.ofFn reg, queried) = Sum.inl res
        rw [getD_list_ofFn, getD_list_ofFn]; simp only [hlt, ↓reduceIte]; exact hk

/-- Embeds a closed finite-depth `RealAlgTree ι 0` into a general `OracleRealAlgTree ι`. -/
def RealAlgTree.toOracleRealAlgTree (t : RealAlgTree ι 0) : OracleRealAlgTree ι :=
  AlgTree.toOracleAlgTree (α := Fin) (fun idx ↦ (idx : ℕ)) ⟨0, t⟩

/-- Embeds a finite-depth `FinsetRealAlgTree ι` into a general `OracleFinsetAlgTree ι`. -/
def FinsetRealAlgTree.toOracleFinsetAlgTree (t : FinsetRealAlgTree ι) :
    OracleFinsetAlgTree ι :=
  AlgTree.toOracleAlgTree (α := fun n ↦ List (Fin n)) (fun idxs ↦ idxs.map Fin.val) ⟨0, t⟩

/-- Every finite-depth `RealAlgTree ι 0` embeds into a halting `OracleRealAlgTree ι`. -/
theorem RealAlgTree.toOracleRealAlgTree_spec (t : RealAlgTree ι 0) (f : ι → ℝ) :
    t.toOracleRealAlgTree.HaltsOn f ∧
      t.toOracleRealAlgTree.eval f = RealAlgTree.eval t f := by
  obtain ⟨k, res, hk, hev⟩ :=
    execFrom_algTree (α := Fin) (fun {m} (idx : Fin m) ↦ (idx : ℕ)) (fun r idx ↦ r idx)
      (fun out regs ↦ regs.getD out 0) (fun reg idx ↦ getD_list_ofFn reg idx)
      ⟨0, t⟩ f t (fun i ↦ Fin.elim0 i) []
  have h0 : (List.ofFn (fun i : Fin 0 ↦ Fin.elim0 i) : List ℝ) = [] := rfl
  rw [h0] at hk
  obtain ⟨hhalts, hout⟩ := OracleAlgTree.outcome_eq_of_exec_eq_some hk
  refine ⟨hhalts, ?_⟩
  rw [OracleRealAlgTree.eval, RealAlgTree.toOracleRealAlgTree, hout]
  exact hev

/-- Every finite-depth `FinsetRealAlgTree ι` embeds into a halting `OracleFinsetAlgTree ι`. -/
theorem FinsetRealAlgTree.toOracleFinsetAlgTree_spec (t : FinsetRealAlgTree ι) (f : ι → ℝ) :
    t.toOracleFinsetAlgTree.HaltsOn f ∧
      t.toOracleFinsetAlgTree.evalFinset f = FinsetRealAlgTree.evalFinset t f := by
  obtain ⟨k, res, hk, hev⟩ :=
    execFrom_algTree (α := fun n ↦ List (Fin n))
      (fun {m} (idxs : List (Fin m)) ↦ idxs.map Fin.val)
      (fun r idxs ↦ (idxs.map r).toFinset)
      (fun out regs ↦ (out.map fun i ↦ regs.getD i 0).toFinset)
      (fun reg idxs ↦ by simp [Function.comp_def])
      ⟨0, t⟩ f t (fun i ↦ Fin.elim0 i) []
  have h0 : (List.ofFn (fun i : Fin 0 ↦ Fin.elim0 i) : List ℝ) = [] := rfl
  rw [h0] at hk
  obtain ⟨hhalts, hout⟩ := OracleAlgTree.outcome_eq_of_exec_eq_some hk
  refine ⟨hhalts, ?_⟩
  rw [OracleFinsetAlgTree.evalFinset, FinsetRealAlgTree.toOracleFinsetAlgTree, hout]
  exact hev

/-! #### Sequential search combinator `OracleAlgTree.seqSearch` -/

private def AlgStep.shiftReg {ι α β : Type*} [Inhabited β] (base : ℕ) :
    AlgStep ι α → AlgStep ι β
  | .leaf _ => .leaf default
  | .oracle q => .oracle q
  | .add i j => .add (base + i) (base + j)
  | .sub i j => .sub (base + i) (base + j)
  | .mul i j => .mul (base + i) (base + j)
  | .div i j => .div (base + i) (base + j)
  | .sqrt i => .sqrt (base + i)
  | .const c => .const c
  | .branch i j => .branch (base + i) (base + j)

private theorem getD_append_right {γ : Type*} (l₁ l₂ : List γ) (i : ℕ) (d : γ) :
    (l₁ ++ l₂).getD (l₁.length + i) d = l₂.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

private theorem shiftReg_pushVal {ι α β : Type*} [Inhabited β] (op : AlgStep ι α) (f : ι → ℝ)
    (prefixRegs subRegs : List ℝ) :
    (op.shiftReg prefixRegs.length : AlgStep ι β).pushVal f (prefixRegs ++ subRegs) =
      op.pushVal f subRegs := by
  cases op <;> simp only [AlgStep.shiftReg, AlgStep.pushVal, getD_append_right]

private theorem shiftReg_prependQuery {ι α β : Type*} [Inhabited β] (op : AlgStep ι α) (base : ℕ)
    (queried : List ι) :
    (op.shiftReg base : AlgStep ι β).prependQuery queried = op.prependQuery queried := by
  cases op <;> rfl

private theorem shiftReg_isPush {ι α β : Type*} [Inhabited β] (op : AlgStep ι α) (base : ℕ)
    (h : op.isPush = true) : (op.shiftReg base : AlgStep ι β).isPush = true := by
  cases op <;> simp_all [AlgStep.isPush, AlgStep.shiftReg]

private inductive SearchState {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) : Type u where
  | startRound (m base : ℕ) : SearchState alg err
  | runErr (m threshReg base regLen : ℕ) (s : (err m).State) : SearchState alg err
  | runAlg (m base : ℕ) (s : (alg m).State) : SearchState alg err

private def searchStep {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ) :
    SearchState alg err →
      AlgStep ι (List ℕ) × SearchState alg err × SearchState alg err
  | .startRound m base =>
      let nextSt := SearchState.runErr m base (base + 1) (base + 1) (err m).init
      (.const (1 / 2 ^ k), nextSt, nextSt)
  | .runErr m threshReg base regLen s =>
      let (op, s₁, s₂) := (err m).step s
      match op with
      | .leaf outIdx =>
          (.branch threshReg (base + outIdx), .startRound (m + 1) regLen,
            .runAlg m regLen (alg m).init)
      | .branch i j =>
          (.branch (base + i) (base + j),
            .runErr m threshReg base regLen s₁, .runErr m threshReg base regLen s₂)
      | _ =>
          let nextSt := SearchState.runErr m threshReg base (regLen + 1) s₁
          (op.shiftReg base, nextSt, nextSt)
  | .runAlg m base s =>
      let (op, s₁, s₂) := (alg m).step s
      match op with
      | .leaf outIdxs =>
          let st := SearchState.runAlg m base s
          (.leaf (outIdxs.map (base + ·)), st, st)
      | .branch i j =>
          (.branch (base + i) (base + j), .runAlg m base s₁, .runAlg m base s₂)
      | _ =>
          let nextSt := SearchState.runAlg m base s₁
          (op.shiftReg base, nextSt, nextSt)

/-- Sequential search combinator running `err 0, err 1, ...` until the first index `m` with
`err m ≤ 2⁻ᵏ`, and then returning the output of `alg m`. -/
def OracleAlgTree.seqSearch {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ) :
    OracleFinsetAlgTree ι where
  State := SearchState alg err
  init := .startRound 0 0
  step := searchStep alg err k

private theorem searchStep_runErr_of_isPush {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    (m threshReg base regLen : ℕ) (s : (err m).State)
    (hpush : ((err m).step s).1.isPush = true) :
    searchStep alg err k (.runErr m threshReg base regLen s) =
      (((err m).step s).1.shiftReg base,
        .runErr m threshReg base (regLen + 1) ((err m).step s).2.1,
        .runErr m threshReg base (regLen + 1) ((err m).step s).2.1) := by
  rcases h : (err m).step s with ⟨op, s₁, s₂⟩
  cases op <;> simp_all [AlgStep.isPush, searchStep]

private theorem searchStep_runAlg_of_isPush {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    (m base : ℕ) (s : (alg m).State)
    (hpush : ((alg m).step s).1.isPush = true) :
    searchStep alg err k (.runAlg m base s) =
      (((alg m).step s).1.shiftReg base,
        .runAlg m base ((alg m).step s).2.1,
        .runAlg m base ((alg m).step s).2.1) := by
  rcases h : (alg m).step s with ⟨op, s₁, s₂⟩
  cases op <;> simp_all [AlgStep.isPush, searchStep]

private theorem stepState_seqSearch_startRound {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    (f : ι → ℝ) (m : ℕ) (pref : List ℝ) (qAcc : List ι) :
    (OracleAlgTree.seqSearch alg err k).stepState f (.startRound m pref.length, pref, qAcc) =
      Sum.inr (.runErr m pref.length (pref.length + 1) (pref.length + 1) (err m).init,
        pref ++ [((1 / 2 ^ k : ℚ) : ℝ)], qAcc) :=
  rfl

private theorem searchStep_runErr_leaf {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    {m threshReg base regLen outIdx : ℕ} {s s₁ s₂ : (err m).State}
    (hst : (err m).step s = (.leaf outIdx, s₁, s₂)) :
    searchStep alg err k (.runErr m threshReg base regLen s) =
      (.branch threshReg (base + outIdx), .startRound (m + 1) regLen,
        .runAlg m regLen (alg m).init) := by
  simp only [searchStep, hst]

private theorem searchStep_runErr_branch {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    {m threshReg base regLen i j : ℕ} {s s₁ s₂ : (err m).State}
    (hst : (err m).step s = (.branch i j, s₁, s₂)) :
    searchStep alg err k (.runErr m threshReg base regLen s) =
      (.branch (base + i) (base + j),
        .runErr m threshReg base regLen s₁, .runErr m threshReg base regLen s₂) := by
  simp only [searchStep, hst]

private theorem searchStep_runAlg_leaf {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    {m base : ℕ} {outIdxs : List ℕ} {s s₁ s₂ : (alg m).State}
    (hst : (alg m).step s = (.leaf outIdxs, s₁, s₂)) :
    searchStep alg err k (.runAlg m base s) =
      (.leaf (outIdxs.map (base + ·)), .runAlg m base s, .runAlg m base s) := by
  simp only [searchStep, hst]

private theorem searchStep_runAlg_branch {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    {m base i j : ℕ} {s s₁ s₂ : (alg m).State}
    (hst : (alg m).step s = (.branch i j, s₁, s₂)) :
    searchStep alg err k (.runAlg m base s) =
      (.branch (base + i) (base + j), .runAlg m base s₁, .runAlg m base s₂) := by
  simp only [searchStep, hst]

private theorem execFrom_seqSearch_err {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    (f : ι → ℝ) (m threshReg : ℕ) (prefixRegs : List ℝ) :
    ∀ (steps : ℕ) (s : (err m).State) (subRegs : List ℝ) (subQ qAcc : List ι)
      {res : ExecOutcome ι ℕ},
      (err m).execFrom f steps (s, subRegs, subQ) = Sum.inl res →
      ∃ (totalSteps : ℕ) (qAcc' : List ι),
        (OracleAlgTree.seqSearch alg err k).execFrom f totalSteps
          (.runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length) s,
            prefixRegs ++ subRegs, qAcc) =
          Sum.inr
            (if (prefixRegs ++ res.regs).getD threshReg 0 <
                (prefixRegs ++ res.regs).getD (prefixRegs.length + res.out) 0
              then .startRound (m + 1) (prefixRegs.length + res.regs.length)
              else .runAlg m (prefixRegs.length + res.regs.length) (alg m).init,
            prefixRegs ++ res.regs, qAcc')
  | 0, _, _, _, _, _, h => by simp [OracleAlgTree.execFrom] at h
  | steps + 1, s, subRegs, subQ, qAcc, res, h => by
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply] at h
      rcases hst : (err m).step s with ⟨op, s₁, s₂⟩
      cases op with
      | leaf outIdx =>
          simp only [OracleAlgTree.stepState, hst, Sum.elim_inr, iterate_sum_inl_left] at h
          cases h; refine ⟨1, qAcc, ?_⟩
          have hs' :
              (OracleAlgTree.seqSearch alg err k).step
                (.runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length) s) =
                (.branch threshReg (prefixRegs.length + outIdx),
                  .startRound (m + 1) (prefixRegs.length + subRegs.length),
                  .runAlg m (prefixRegs.length + subRegs.length) (alg m).init) :=
            searchStep_runErr_leaf alg err k hst
          rw [execFrom_succ_inr _ f 0 _ _
            (stepState_of_branch _ f (prefixRegs ++ subRegs) qAcc hs')]
          rfl
      | branch i j =>
          simp only [OracleAlgTree.stepState, hst, Sum.elim_inr] at h
          have hi := getD_append_right prefixRegs subRegs i 0
          have hj := getD_append_right prefixRegs subRegs j 0
          have hs' :
              (OracleAlgTree.seqSearch alg err k).step
                (.runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length) s) =
                (.branch (prefixRegs.length + i) (prefixRegs.length + j),
                  .runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length) s₁,
                  .runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length) s₂) :=
            searchStep_runErr_branch alg err k hst
          by_cases hlt : subRegs.getD i 0 < subRegs.getD j 0
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨ts, qAcc', hts⟩ :=
              execFrom_seqSearch_err alg err k f m threshReg prefixRegs steps s₁ subRegs subQ qAcc h
            refine ⟨ts + 1, qAcc', ?_⟩
            rw [execFrom_succ_inr _ f ts _ _
              (stepState_of_branch _ f (prefixRegs ++ subRegs) qAcc hs')]
            rw [hi, hj]; simp only [hlt, ↓reduceIte]; exact hts
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨ts, qAcc', hts⟩ :=
              execFrom_seqSearch_err alg err k f m threshReg prefixRegs steps s₂ subRegs subQ qAcc h
            refine ⟨ts + 1, qAcc', ?_⟩
            rw [execFrom_succ_inr _ f ts _ _
              (stepState_of_branch _ f (prefixRegs ++ subRegs) qAcc hs')]
            rw [hi, hj]; simp only [hlt, ↓reduceIte]; exact hts
      | _ =>
          have hpush : ((err m).step s).1.isPush = true := by simp [hst, AlgStep.isPush]
          simp only [Sum.elim_inr, stepState_of_isPush (err m) f s subRegs subQ hpush] at h
          obtain ⟨ts, qAcc', hts⟩ :=
            execFrom_seqSearch_err alg err k f m threshReg prefixRegs steps ((err m).step s).2.1
              (subRegs ++ [((err m).step s).1.pushVal f subRegs])
              (((err m).step s).1.prependQuery subQ) (((err m).step s).1.prependQuery qAcc) h
          refine ⟨ts + 1, qAcc', ?_⟩
          have hnext := searchStep_runErr_of_isPush alg err k m threshReg prefixRegs.length
            (prefixRegs.length + subRegs.length) s hpush
          have hpush' :
              ((OracleAlgTree.seqSearch alg err k).step
                (.runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length)
                  s)).1.isPush = true := by
            change (searchStep alg err k _).1.isPush = true
            rw [hnext]; exact shiftReg_isPush _ _ hpush
          rw [execFrom_succ_inr _ f ts _ _ (stepState_of_isPush _ f _ _ _ hpush')]
          have hstep_seq :
              (OracleAlgTree.seqSearch alg err k).step
                (.runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length) s) =
                (((err m).step s).1.shiftReg prefixRegs.length,
                  .runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length + 1)
                    ((err m).step s).2.1,
                  .runErr m threshReg prefixRegs.length (prefixRegs.length + subRegs.length + 1)
                    ((err m).step s).2.1) := hnext
          rw [hstep_seq]; dsimp only
          rw [shiftReg_pushVal, shiftReg_prependQuery, List.append_assoc]
          simpa only [List.length_append, List.length_singleton, add_assoc] using hts

private theorem execFrom_seqSearch_alg {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    (f : ι → ℝ) (m : ℕ) (prefixRegs : List ℝ) :
    ∀ (steps : ℕ) (s : (alg m).State) (subRegs : List ℝ) (subQ qAcc : List ι)
      {res : ExecOutcome ι (List ℕ)},
      (alg m).execFrom f steps (s, subRegs, subQ) = Sum.inl res →
      ∃ qAcc' : List ι,
        (OracleAlgTree.seqSearch alg err k).execFrom f steps
          (.runAlg m prefixRegs.length s, prefixRegs ++ subRegs, qAcc) =
          Sum.inl ⟨res.out.map (prefixRegs.length + ·), prefixRegs ++ res.regs, qAcc'⟩
  | 0, _, _, _, _, _, h => by simp [OracleAlgTree.execFrom] at h
  | steps + 1, s, subRegs, subQ, qAcc, res, h => by
      rw [OracleAlgTree.execFrom, Function.iterate_succ_apply] at h
      rcases hst : (alg m).step s with ⟨op, s₁, s₂⟩
      cases op with
      | leaf outIdxs =>
          simp only [OracleAlgTree.stepState, hst, Sum.elim_inr, iterate_sum_inl_left] at h
          cases h; refine ⟨qAcc, ?_⟩
          have hs' :
              (OracleAlgTree.seqSearch alg err k).step (.runAlg m prefixRegs.length s) =
                (.leaf (outIdxs.map (prefixRegs.length + ·)),
                  .runAlg m prefixRegs.length s, .runAlg m prefixRegs.length s) :=
            searchStep_runAlg_leaf alg err k hst
          exact execFrom_succ_inl _ f steps _
            (stepState_of_leaf _ f (prefixRegs ++ subRegs) qAcc hs')
      | branch i j =>
          simp only [OracleAlgTree.stepState, hst, Sum.elim_inr] at h
          have hi := getD_append_right prefixRegs subRegs i 0
          have hj := getD_append_right prefixRegs subRegs j 0
          have hs' :
              (OracleAlgTree.seqSearch alg err k).step (.runAlg m prefixRegs.length s) =
                (.branch (prefixRegs.length + i) (prefixRegs.length + j),
                  .runAlg m prefixRegs.length s₁, .runAlg m prefixRegs.length s₂) :=
            searchStep_runAlg_branch alg err k hst
          by_cases hlt : subRegs.getD i 0 < subRegs.getD j 0
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨qAcc', hts⟩ :=
              execFrom_seqSearch_alg alg err k f m prefixRegs steps s₁ subRegs subQ qAcc h
            refine ⟨qAcc', ?_⟩
            rw [execFrom_succ_inr _ f steps _ _
              (stepState_of_branch _ f (prefixRegs ++ subRegs) qAcc hs')]
            rw [hi, hj]; simp only [hlt, ↓reduceIte]; exact hts
          · simp only [hlt, ↓reduceIte] at h
            obtain ⟨qAcc', hts⟩ :=
              execFrom_seqSearch_alg alg err k f m prefixRegs steps s₂ subRegs subQ qAcc h
            refine ⟨qAcc', ?_⟩
            rw [execFrom_succ_inr _ f steps _ _
              (stepState_of_branch _ f (prefixRegs ++ subRegs) qAcc hs')]
            rw [hi, hj]; simp only [hlt, ↓reduceIte]; exact hts
      | _ =>
          have hpush : ((alg m).step s).1.isPush = true := by simp [hst, AlgStep.isPush]
          simp only [Sum.elim_inr, stepState_of_isPush (alg m) f s subRegs subQ hpush] at h
          obtain ⟨qAcc', hts⟩ :=
            execFrom_seqSearch_alg alg err k f m prefixRegs steps ((alg m).step s).2.1
              (subRegs ++ [((alg m).step s).1.pushVal f subRegs])
              (((alg m).step s).1.prependQuery subQ) (((alg m).step s).1.prependQuery qAcc) h
          refine ⟨qAcc', ?_⟩
          have hnext := searchStep_runAlg_of_isPush alg err k m prefixRegs.length s hpush
          have hpush' :
              ((OracleAlgTree.seqSearch alg err k).step
                (.runAlg m prefixRegs.length s)).1.isPush = true := by
            change (searchStep alg err k _).1.isPush = true
            rw [hnext]; exact shiftReg_isPush _ _ hpush
          rw [execFrom_succ_inr _ f steps _ _ (stepState_of_isPush _ f _ _ _ hpush')]
          have hstep_seq :
              (OracleAlgTree.seqSearch alg err k).step (.runAlg m prefixRegs.length s) =
                (((alg m).step s).1.shiftReg prefixRegs.length,
                  .runAlg m prefixRegs.length ((alg m).step s).2.1,
                  .runAlg m prefixRegs.length ((alg m).step s).2.1) := hnext
          rw [hstep_seq]; dsimp only
          rw [shiftReg_pushVal, shiftReg_prependQuery, List.append_assoc]
          exact hts

private theorem seqSearch_round_step {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    {f : ι → ℝ} (m : ℕ) (herr : (err m).HaltsOn f) (pref : List ℝ) (qAcc : List ι) :
    ∃ (steps : ℕ) (qAcc' : List ι),
      let nextRegs := pref ++ [(2 : ℝ)⁻¹ ^ k] ++ ((err m).outcome f).regs
      (OracleAlgTree.seqSearch alg err k).execFrom f (steps + 1)
        (.startRound m pref.length, pref, qAcc) =
        Sum.inr
          (if (2 : ℝ)⁻¹ ^ k < (err m).eval f
            then .startRound (m + 1) nextRegs.length
            else .runAlg m nextRegs.length (alg m).init,
          nextRegs, qAcc') := by
  obtain ⟨s₂, hs₂⟩ := (err m).exec_eq_some_outcome herr
  obtain ⟨s₃, qAcc', hs₃⟩ :=
    execFrom_seqSearch_err alg err k f m pref.length (pref ++ [(2 : ℝ)⁻¹ ^ k]) s₂ (err m).init
      [] [] qAcc hs₂
  have hthresh_cast : ((1 / 2 ^ k : ℚ) : ℝ) = (2 : ℝ)⁻¹ ^ k := by push_cast; rw [one_div, inv_pow]
  have hthresh_get :
      ((pref ++ [(2 : ℝ)⁻¹ ^ k]) ++ ((err m).outcome f).regs).getD pref.length 0 =
        (2 : ℝ)⁻¹ ^ k := by
    have hlen : pref.length = pref.length + 0 := rfl
    rw [List.append_assoc, hlen, getD_append_right]; rfl
  have herr_get :
      ((pref ++ [(2 : ℝ)⁻¹ ^ k]) ++ ((err m).outcome f).regs).getD
        ((pref ++ [(2 : ℝ)⁻¹ ^ k]).length + ((err m).outcome f).out) 0 = (err m).eval f :=
    getD_append_right (pref ++ [(2 : ℝ)⁻¹ ^ k]) ((err m).outcome f).regs ((err m).outcome f).out 0
  rw [hthresh_get, herr_get] at hs₃
  simp only [List.length_append, List.length_singleton, List.length_nil, List.append_nil,
    Nat.add_zero, add_assoc] at hs₃
  rw [Nat.add_comm 1 ((err m).outcome f).regs.length] at hs₃
  refine ⟨s₃, qAcc', ?_⟩
  rw [execFrom_succ_inr _ f s₃ _ _ (stepState_seqSearch_startRound alg err k f m pref qAcc),
    hthresh_cast]
  simpa only [List.length_append, List.length_singleton, add_assoc,
    Nat.add_comm ((err m).outcome f).regs.length 1] using hs₃

/-- Specification of `OracleAlgTree.seqSearch`. -/
theorem OracleAlgTree.seqSearch_spec {ι : Type u}
    (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι) (k : ℕ)
    {f : ι → ℝ} (halg : ∀ m, (alg m).HaltsOn f) (herr : ∀ m, (err m).HaltsOn f)
    (htend : Filter.Tendsto (fun m ↦ (err m).eval f) Filter.atTop (nhds 0)) :
    (OracleAlgTree.seqSearch alg err k).HaltsOn f ∧
      ∃ m : ℕ, (err m).eval f ≤ (2 : ℝ)⁻¹ ^ k ∧
        (OracleAlgTree.seqSearch alg err k).evalFinset f = (alg m).evalFinset f := by
  have hthresh_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hex : ∃ m : ℕ, (err m).eval f ≤ (2 : ℝ)⁻¹ ^ k := by
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hthresh_pos)).exists
    exact ⟨m, le_of_lt hm⟩
  classical
  let m₀ := Nat.find hex
  have hm₀_le : (err m₀).eval f ≤ (2 : ℝ)⁻¹ ^ k := Nat.find_spec hex
  have hm₀_lt : ∀ m < m₀, (2 : ℝ)⁻¹ ^ k < (err m).eval f :=
    fun m hm ↦ lt_of_not_ge (Nat.find_min hex hm)
  have hprefix :
      ∀ m ≤ m₀, ∃ (steps : ℕ) (prefixRegs : List ℝ) (qAcc : List ι),
        (OracleAlgTree.seqSearch alg err k).execFrom f steps (.startRound 0 0, [], []) =
          Sum.inr (.startRound m prefixRegs.length, prefixRegs, qAcc) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, [], [], rfl⟩
    | succ m ih =>
        intro hm
        obtain ⟨s₁, pref, qAcc, hs₁⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨s₂, qAcc', hs₂⟩ := seqSearch_round_step alg err k m (herr m) pref qAcc
        refine ⟨(s₂ + 1) + s₁, pref ++ [(2 : ℝ)⁻¹ ^ k] ++ ((err m).outcome f).regs, qAcc', ?_⟩
        have hlt := hm₀_lt m hm
        rw [execFrom_add _ f (s₂ + 1) s₁ _ _ hs₁, hs₂]
        simp only [hlt, ↓reduceIte]
  obtain ⟨s₁, pref, qAcc, hs₁⟩ := hprefix m₀ le_rfl
  obtain ⟨s₂, qAcc', hs₂⟩ := seqSearch_round_step alg err k m₀ (herr m₀) pref qAcc
  let algPref := pref ++ [(2 : ℝ)⁻¹ ^ k] ++ ((err m₀).outcome f).regs
  obtain ⟨s₄, hs₄⟩ := (alg m₀).exec_eq_some_outcome (halg m₀)
  obtain ⟨qAcc'', hs₄'⟩ :=
    execFrom_seqSearch_alg alg err k f m₀ algPref s₄ (alg m₀).init [] [] qAcc' hs₄
  have hnot_lt : ¬ ((2 : ℝ)⁻¹ ^ k < (err m₀).eval f) := not_lt_of_ge hm₀_le
  have hmid :
      (OracleAlgTree.seqSearch alg err k).execFrom f ((s₂ + 1) + s₁) (.startRound 0 0, [], []) =
        Sum.inr (.runAlg m₀ algPref.length (alg m₀).init, algPref ++ [], qAcc') := by
    rw [execFrom_add _ f (s₂ + 1) s₁ _ _ hs₁, hs₂]
    simp only [hnot_lt, ↓reduceIte, algPref, List.append_nil]
  have hexec :
      (OracleAlgTree.seqSearch alg err k).exec f (s₄ + ((s₂ + 1) + s₁)) =
        Sum.inl
          ⟨((alg m₀).outcome f).out.map (algPref.length + ·),
            algPref ++ ((alg m₀).outcome f).regs, qAcc''⟩ := by
    rw [OracleAlgTree.exec]
    change (OracleAlgTree.seqSearch alg err k).execFrom f (s₄ + ((s₂ + 1) + s₁))
      (.startRound 0 0, [], []) = _
    rw [execFrom_add _ f s₄ ((s₂ + 1) + s₁) _ _ hmid]
    exact hs₄'
  obtain ⟨hhalts, hout⟩ := OracleAlgTree.outcome_eq_of_exec_eq_some hexec
  refine ⟨hhalts, m₀, hm₀_le, ?_⟩
  simp only [OracleFinsetAlgTree.evalFinset, hout, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  exact getD_append_right algPref ((alg m₀).outcome f).regs i 0

end GeneralTrees

/-! ### Solvability complexity index $1$ ($\Delta_1^A$) and error-control equivalence -/

section SolvabilityComplexityOne

private theorem snoc_zero_apply (x : ℝ) :
    @Fin.snoc 0 (fun _ ↦ ℝ) (fun i ↦ Fin.elim0 i) x 0 = x :=
  @Fin.snoc_last 0 (fun _ ↦ ℝ) x (fun i ↦ Fin.elim0 i)

/-- A set-valued computational problem $P = (\Omega, \Lambda, \mathcal{P}(\mathbb{R}), \Xi)$
has solvability complexity index at most $1$ ($P \in \Delta_1^A$) if there exists a sequence of
oracle algebraic computation trees $(\Gamma_n)_{n \in \mathbb{N}}$ halting on every
$\omega \in \Omega$, returning nonempty finite subsets $\Gamma_n(\omega) \subseteq \mathbb{R}$
at finite extended Hausdorff distance from $\Xi(\omega)$ (`Metric.hausdorffEDist ≠ ⊤`, ensuring
$\Xi(\omega)$ is nonempty and bounded), and satisfying
$d_{\mathrm{H}}(\Gamma_n(\omega), \Xi(\omega)) < 2^{-n}$. -/
@[expose]
def HasSolvabilityComplexityOne {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι) : Prop :=
  ∃ alg : ℕ → OracleFinsetAlgTree ι,
    ∀ (ω : Ω) (n : ℕ),
      (alg n).HaltsOn (P.evalAt ω) ∧
      (alg n).evalFinset (P.evalAt ω) ≠ ∅ ∧
      Metric.hausdorffEDist
        (((alg n).evalFinset (P.evalAt ω) : Finset ℝ) : Set ℝ)
        (P.problemMap ω) ≠ ⊤ ∧
      Metric.hausdorffDist
        (((alg n).evalFinset (P.evalAt ω) : Finset ℝ) : Set ℝ)
        (P.problemMap ω) < (2 : ℝ)⁻¹ ^ n

/-- Error-control characterization of $\Delta_1^A$: $P \in \Delta_1^A$ iff there exist halting
oracle algebraic computation trees $(\Gamma_n, \varepsilon_n)$ with
$\Gamma_n(\omega) \ne \emptyset$, $\varepsilon_n(\omega) > 0$, finite extended Hausdorff distance
from $\Gamma_n(\omega)$ to $\Xi(\omega)$, $d_{\mathrm{H}}(\Gamma_n(\omega), \Xi(\omega)) <
\varepsilon_n(\omega)$, and $\varepsilon_n(\omega) \to 0$. -/
theorem hasSolvabilityComplexityOne_iff_exists_errorBound {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι) :
    HasSolvabilityComplexityOne P ↔
      ∃ (alg : ℕ → OracleFinsetAlgTree ι) (err : ℕ → OracleRealAlgTree ι),
        (∀ (ω : Ω) (n : ℕ),
          (alg n).HaltsOn (P.evalAt ω) ∧
          (err n).HaltsOn (P.evalAt ω) ∧
          (alg n).evalFinset (P.evalAt ω) ≠ ∅ ∧
          0 < (err n).eval (P.evalAt ω) ∧
          Metric.hausdorffEDist
            (((alg n).evalFinset (P.evalAt ω) : Finset ℝ) : Set ℝ)
            (P.problemMap ω) ≠ ⊤ ∧
          Metric.hausdorffDist
            (((alg n).evalFinset (P.evalAt ω) : Finset ℝ) : Set ℝ)
            (P.problemMap ω) < (err n).eval (P.evalAt ω)) ∧
        (∀ ω : Ω,
          Filter.Tendsto (fun n ↦ (err n).eval (P.evalAt ω)) Filter.atTop (nhds 0)) := by
  constructor
  · rintro ⟨alg, halg⟩
    refine ⟨alg,
      fun n ↦ RealAlgTree.toOracleRealAlgTree (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0)),
      ?_, ?_⟩
    · intro ω n
      obtain ⟨hhalts, hne, hed, hdist⟩ := halg ω n
      obtain ⟨herr_halts, herr_eq⟩ :=
        RealAlgTree.toOracleRealAlgTree_spec (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0))
          (P.evalAt ω)
      have herr_val :
          (RealAlgTree.toOracleRealAlgTree
            (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0))).eval (P.evalAt ω) = (2 : ℝ)⁻¹ ^ n := by
        rw [herr_eq, RealAlgTree.eval, RealAlgTree.evalFrom, AlgTree.evalWith, AlgTree.evalWith,
          snoc_zero_apply]
        push_cast; rw [one_div, inv_pow]
      refine ⟨hhalts, herr_halts, hne, by rw [herr_val]; positivity, hed,
        by rw [herr_val]; exact hdist⟩
    · intro ω
      have hev :
          (fun n ↦ (RealAlgTree.toOracleRealAlgTree
            (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0))).eval (P.evalAt ω)) =
          (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
        ext n
        rw [(RealAlgTree.toOracleRealAlgTree_spec
          (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0)) (P.evalAt ω)).2,
          RealAlgTree.eval, RealAlgTree.evalFrom, AlgTree.evalWith, AlgTree.evalWith,
          snoc_zero_apply]
        push_cast; rw [one_div, inv_pow]
      rw [hev]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · rintro ⟨alg, err, hbound, htend⟩
    refine ⟨fun k ↦ OracleAlgTree.seqSearch alg err k, fun ω k ↦ ?_⟩
    obtain ⟨hhalts, m, hm_le, heq⟩ :=
      OracleAlgTree.seqSearch_spec alg err k
        (fun m ↦ (hbound ω m).1) (fun m ↦ (hbound ω m).2.1) (htend ω)
    obtain ⟨_, _, hne, _, hed, hdist⟩ := hbound ω m
    exact ⟨hhalts, by rw [heq]; exact hne, by rw [heq]; exact hed,
      by rw [heq]; exact lt_of_lt_of_le hdist hm_le⟩

/-- Sufficient error-control criterion for `HasSolvabilityComplexityOne` using finite-depth
algebraic computation trees. -/
theorem hasSolvabilityComplexityOne_of_finsetTree_errorBound {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι)
    (alg : ℕ → FinsetRealAlgTree ι) (err : ℕ → RealAlgTree ι 0)
    (hbound : ∀ (ω : Ω) (n : ℕ),
      FinsetRealAlgTree.evalFinset (alg n) (P.evalAt ω) ≠ ∅ ∧
      0 < RealAlgTree.eval (err n) (P.evalAt ω) ∧
      Metric.hausdorffEDist
        ((FinsetRealAlgTree.evalFinset (alg n) (P.evalAt ω) : Finset ℝ) : Set ℝ)
        (P.problemMap ω) ≠ ⊤ ∧
      Metric.hausdorffDist
        ((FinsetRealAlgTree.evalFinset (alg n) (P.evalAt ω) : Finset ℝ) : Set ℝ)
        (P.problemMap ω) < RealAlgTree.eval (err n) (P.evalAt ω))
    (htend : ∀ ω : Ω,
      Filter.Tendsto (fun n ↦ RealAlgTree.eval (err n) (P.evalAt ω)) Filter.atTop (nhds 0)) :
    HasSolvabilityComplexityOne P := by
  rw [hasSolvabilityComplexityOne_iff_exists_errorBound]
  refine ⟨fun n ↦ FinsetRealAlgTree.toOracleFinsetAlgTree (alg n),
    fun n ↦ RealAlgTree.toOracleRealAlgTree (err n), ?_, ?_⟩
  · intro ω n
    obtain ⟨halg_h, halg_eq⟩ := FinsetRealAlgTree.toOracleFinsetAlgTree_spec (alg n) (P.evalAt ω)
    obtain ⟨herr_h, herr_eq⟩ := RealAlgTree.toOracleRealAlgTree_spec (err n) (P.evalAt ω)
    obtain ⟨hne, hpos, hed, hdist⟩ := hbound ω n
    exact ⟨halg_h, herr_h, by rwa [halg_eq], by rwa [herr_eq], by rwa [halg_eq],
      by rwa [halg_eq, herr_eq]⟩
  · intro ω
    have heq :
        (fun n ↦ (RealAlgTree.toOracleRealAlgTree (err n)).eval (P.evalAt ω)) =
        (fun n ↦ RealAlgTree.eval (err n) (P.evalAt ω)) :=
      funext fun n ↦ (RealAlgTree.toOracleRealAlgTree_spec (err n) (P.evalAt ω)).2
    rw [heq]; exact htend ω

/-- Sufficient criterion for `HasSolvabilityComplexityOne` from finite-depth set trees achieving
accuracy $2^{-n}$ at finite extended Hausdorff distance. -/
theorem hasSolvabilityComplexityOne_of_finsetTree {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι)
    (alg : ℕ → FinsetRealAlgTree ι)
    (hbound : ∀ (ω : Ω) (n : ℕ),
      FinsetRealAlgTree.evalFinset (alg n) (P.evalAt ω) ≠ ∅ ∧
      Metric.hausdorffEDist
        ((FinsetRealAlgTree.evalFinset (alg n) (P.evalAt ω) : Finset ℝ) : Set ℝ)
        (P.problemMap ω) ≠ ⊤ ∧
      Metric.hausdorffDist
        ((FinsetRealAlgTree.evalFinset (alg n) (P.evalAt ω) : Finset ℝ) : Set ℝ)
        (P.problemMap ω) < (2 : ℝ)⁻¹ ^ n) :
    HasSolvabilityComplexityOne P := by
  refine hasSolvabilityComplexityOne_of_finsetTree_errorBound P alg
    (fun n ↦ AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0)) ?_ ?_
  · intro ω n
    obtain ⟨hne, hed, hdist⟩ := hbound ω n
    have herr :
        RealAlgTree.eval (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0)) (P.evalAt ω) =
          (2 : ℝ)⁻¹ ^ n := by
      rw [RealAlgTree.eval, RealAlgTree.evalFrom, AlgTree.evalWith, AlgTree.evalWith,
        snoc_zero_apply]
      push_cast; rw [one_div, inv_pow]
    exact ⟨hne, by rw [herr]; positivity, hed, by rw [herr]; exact hdist⟩
  · intro ω
    have heq :
        (fun n ↦ RealAlgTree.eval (AlgTree.const (1 / 2 ^ n) (AlgTree.leaf 0)) (P.evalAt ω)) =
        (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := funext fun n ↦ by
      rw [RealAlgTree.eval, RealAlgTree.evalFrom, AlgTree.evalWith, AlgTree.evalWith,
        snoc_zero_apply]
      push_cast; rw [one_div, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Finite-query indistinguishability barrier against $\Delta_1^A$ solvability. -/
theorem not_hasSolvabilityComplexityOne_of_fooling {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι) (n : ℕ) (ω₀ : Ω)
    (hfool : ∀ Q : Finset ι, ∃ ω₁ : Ω,
      (∀ q ∈ Q, P.evalFn q ω₁ = P.evalFn q ω₀) ∧
      (P.problemMap ω₁).Nonempty ∧
      Bornology.IsBounded (P.problemMap ω₁) ∧
      2 * (2 : ℝ)⁻¹ ^ n ≤ Metric.hausdorffDist (P.problemMap ω₀) (P.problemMap ω₁)) :
    ¬ HasSolvabilityComplexityOne P := by
  classical
  rintro ⟨alg, halg⟩
  obtain ⟨hhalts₀, hne_out₀, _, hdist₀⟩ := halg ω₀ n
  obtain ⟨ω₁, hagree, hne₁, hbdd₁, hsep⟩ := hfool ((alg n).queriedOracles (P.evalAt ω₀))
  obtain ⟨_, _, heval⟩ :=
    (alg n).evalFinset_eq_of_eqOn_queriedOracles hhalts₀
      fun q hq ↦ by simpa [ComputationalProblem.evalAt_apply] using hagree q hq
  have heval' : (alg n).evalFinset (P.evalAt ω₁) = (alg n).evalFinset (P.evalAt ω₀) := heval
  obtain ⟨_, _, _, hdist₁⟩ := halg ω₁ n
  rw [heval'] at hdist₁
  set F : Set ℝ := (((alg n).evalFinset (P.evalAt ω₀) : Finset ℝ) : Set ℝ)
  have hF_ne : F.Nonempty := ⟨_, Finset.mem_coe.mpr
    (Finset.nonempty_iff_ne_empty.mpr hne_out₀).choose_spec⟩
  have hF_bdd : Bornology.IsBounded F := Finset.finite_toSet _ |>.isBounded
  have hed : Metric.hausdorffEDist F (P.problemMap ω₁) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hF_ne hne₁ hF_bdd hbdd₁
  have htri : Metric.hausdorffDist (P.problemMap ω₀) (P.problemMap ω₁) ≤
      Metric.hausdorffDist (P.problemMap ω₀) F + Metric.hausdorffDist F (P.problemMap ω₁) :=
    Metric.hausdorffDist_triangle' hed
  have hcomm : Metric.hausdorffDist (P.problemMap ω₀) F =
      Metric.hausdorffDist F (P.problemMap ω₀) := Metric.hausdorffDist_comm
  rw [hcomm] at htri
  linarith

/-- Any computational problem having an empty target set `P.problemMap ω = ∅` cannot belong to
`HasSolvabilityComplexityOne`. -/
theorem not_hasSolvabilityComplexityOne_of_problemMap_empty {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι) (h : ∃ ω : Ω, P.problemMap ω = ∅) :
    ¬ HasSolvabilityComplexityOne P := by
  rintro ⟨alg, halg⟩
  obtain ⟨ω, hω⟩ := h
  obtain ⟨_, hne, hed, _⟩ := halg ω 0
  have hF_ne : (((alg 0).evalFinset (P.evalAt ω) : Finset ℝ) : Set ℝ).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact ⟨x, hx⟩
  rw [hω, Metric.hausdorffEDist_empty hF_ne] at hed
  exact hed rfl

/-- Any computational problem having an unbounded target set
`¬ Bornology.IsBounded (P.problemMap ω)` cannot belong to `HasSolvabilityComplexityOne`. -/
theorem not_hasSolvabilityComplexityOne_of_not_isBounded {Ω : Type*} {ι : Type u}
    (P : ComputationalProblem Ω (Set ℝ) ι)
    (h : ∃ ω : Ω, ¬ Bornology.IsBounded (P.problemMap ω)) :
    ¬ HasSolvabilityComplexityOne P := by
  rintro ⟨alg, halg⟩
  obtain ⟨ω, hnb⟩ := h
  obtain ⟨_, _, hed, _⟩ := halg ω 0
  set F : Finset ℝ := (alg 0).evalFinset (P.evalAt ω)
  have hF_bdd : Bornology.IsBounded (F : Set ℝ) := F.finite_toSet.isBounded
  rcases hF_bdd.subset_closedBall 0 with ⟨R, hR⟩
  refine hnb ((Metric.isBounded_iff_subset_closedBall 0).2
    ⟨R + (Metric.hausdorffDist (F : Set ℝ) (P.problemMap ω) + 1), fun y hy ↦ ?_⟩)
  have hlt : Metric.hausdorffEDist (P.problemMap ω) (F : Set ℝ) <
      ENNReal.ofReal (Metric.hausdorffDist (F : Set ℝ) (P.problemMap ω) + 1) := by
    rw [Metric.hausdorffEDist_comm]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hed).2 ?_
    change Metric.hausdorffDist (F : Set ℝ) (P.problemMap ω) <
      Metric.hausdorffDist (F : Set ℝ) (P.problemMap ω) + 1
    linarith
  obtain ⟨x, hxF, hyx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hlt
  have hyx_dist : dist y x < Metric.hausdorffDist (F : Set ℝ) (P.problemMap ω) + 1 := by
    rw [dist_edist]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (lt_of_lt_of_le hyx le_top).ne).1 hyx
  have hxR : dist x 0 ≤ R := Metric.mem_closedBall.1 (hR hxF)
  exact Metric.mem_closedBall.2 (by linarith [dist_triangle y x 0])

/-! ### Benchmark instances -/

/-- Exact point-evaluation problem $x \mapsto \{x\}$ on $\mathbb{R}$ with a single oracle. -/
@[expose]
def pointEvalProblem : ComputationalProblem ℝ (Set ℝ) Unit where
  evalFn _ x := x
  problemMap x := {x}

/-- Exact point evaluation on $\mathbb{R}$ belongs to $\Delta_1^A$. -/
theorem hasSolvabilityComplexityOne_pointEvalProblem :
    HasSolvabilityComplexityOne pointEvalProblem := by
  refine hasSolvabilityComplexityOne_of_finsetTree pointEvalProblem
    (fun _ ↦ AlgTree.oracle () (AlgTree.leaf [0])) fun x n ↦ ?_
  have hev :
      FinsetRealAlgTree.evalFinset (AlgTree.oracle () (AlgTree.leaf [0]))
        (pointEvalProblem.evalAt x) = {x} := by
    simp [FinsetRealAlgTree.evalFinset, snoc_zero_apply, pointEvalProblem]
  rw [hev]
  refine ⟨by simp, ?_, ?_⟩
  · simp [pointEvalProblem]
  · simp only [Finset.coe_singleton, pointEvalProblem, Metric.hausdorffDist_self_zero]
    positivity

/-- Single-activation detection problem on binary sequences $\mathbb{N} \to \mathrm{Bool}$. -/
@[expose]
def singleTrueProblem : ComputationalProblem (ℕ → Bool) (Set ℝ) ℕ where
  evalFn i ω := if ω i then 1 else 0
  problemMap ω := by classical exact if ∃ i, ω i = true then {1} else {0}

/-- Single-activation detection on $\mathbb{N} \to \mathrm{Bool}$ does not belong to
$\Delta_1^A$. -/
theorem not_hasSolvabilityComplexityOne_singleTrueProblem :
    ¬ HasSolvabilityComplexityOne singleTrueProblem := by
  classical
  refine not_hasSolvabilityComplexityOne_of_fooling singleTrueProblem 2 (fun _ ↦ false) fun Q ↦ ?_
  let k : ℕ := Q.sup id + 1
  have hk : k ∉ Q := fun hmem ↦ Nat.not_succ_le_self (Q.sup id) (Finset.le_sup (f := id) hmem)
  refine ⟨fun i ↦ decide (i = k), ?_, ?_, ?_, ?_⟩
  · intro q hq; have hne : q ≠ k := fun h ↦ hk (h ▸ hq); simp [singleTrueProblem, hne]
  · simp [singleTrueProblem]
  · simp [singleTrueProblem]
  · have hex : ∃ i, decide (i = k) = true := ⟨k, by simp⟩
    simp only [singleTrueProblem, Bool.false_eq_true, exists_false, ↓reduceIte, hex,
      Metric.hausdorffDist_singleton]
    norm_num [Real.dist_eq]

end SolvabilityComplexityOne

end PaperLib.Computability
