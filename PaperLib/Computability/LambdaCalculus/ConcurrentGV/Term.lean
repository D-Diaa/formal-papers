module

public import PaperLib.Computability.LambdaCalculus.ConcurrentGV.Types
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Concurrent GV Terms, Size, Free Names, and Permutations

This module formalizes source and runtime terms of Concurrent GV over an arbitrary variable-name
type `Name : Type u` and label alphabet `Label : Type v`, together with the source-term predicate,
derived `let`-binding, structural AST size, strong size induction, free-name finsets, and bijective
name permutations.

## Main declarations

- `ConcurrentGV.Term`: inductive source and runtime terms (including explicit substitutions
  `esub` and runtime `sendp`), with `instInhabited` and `instNontrivial`.
- `ConcurrentGV.Term.IsSourceTerm`: predicate characterizing source terms free of runtime nodes,
  with `@[simp]` congruence rules.
- `ConcurrentGV.Term.letIn`, `ConcurrentGV.Term.letIn_def`, `ConcurrentGV.Term.isSourceTerm_letIn`:
  derived sequential `let`-binding.
- `ConcurrentGV.Term.size`, `ConcurrentGV.Term.size_pos`, `ConcurrentGV.Term.size_lt_case_of_mem`,
  `ConcurrentGV.Term.size_rec`: strictly positive AST size and strong induction principle.
- `ConcurrentGV.Term.fn`, `ConcurrentGV.Term.fn_def`, `ConcurrentGV.Term.mem_foldr_fn_iff`:
  free-name finset and membership characterization over `case` branches.
- `ConcurrentGV.Term.perm`, `ConcurrentGV.Term.perm_one`, `ConcurrentGV.Term.perm_mul`,
  `ConcurrentGV.Term.perm_inv_perm`, `ConcurrentGV.Term.perm_perm_inv`,
  `ConcurrentGV.Term.size_perm`, `ConcurrentGV.Term.fn_perm`, `ConcurrentGV.Term.mem_fn_perm`,
  `ConcurrentGV.Term.perm_swap_conj`: bijective name permutations and equivariance laws.
-/

public section

universe u v

namespace ConcurrentGV

/-- Source and runtime terms of Concurrent GV over name type `Name` and label type `Label`. -/
inductive Term (Name : Type u) (Label : Type v) : Type (max u v)
  /-- Variable occurrence `x`. -/
  | var (x : Name) : Term Name Label
  /-- Unit value `()`. -/
  | unit : Term Name Label
  /-- Abstraction `λx.M`. -/
  | lam (x : Name) (body : Term Name Label) : Term Name Label
  /-- Application `M N`. -/
  | app (fn arg : Term Name Label) : Term Name Label
  /-- Pair `(M, N)`. -/
  | pair (fst snd : Term Name Label) : Term Name Label
  /-- Pair elimination `let (x, y) = M in N`. -/
  | letPair (x y : Name) (scrutinee body : Term Name Label) : Term Name Label
  /-- Channel creation primitive `new`. -/
  | newChan : Term Name Label
  /-- Thread creation primitive `spawn M`. -/
  | spawn (body : Term Name Label) : Term Name Label
  /-- Channel send primitive `send M`. -/
  | send (arg : Term Name Label) : Term Name Label
  /-- Channel receive primitive `recv M`. -/
  | recv (arg : Term Name Label) : Term Name Label
  /-- Label selection `select ℓ M`. -/
  | select (label : Label) (arg : Term Name Label) : Term Name Label
  /-- Case branching `case M of {ℓᵢ : Nᵢ}`. -/
  | case (scrutinee : Term Name Label) (branches : List (Label × Term Name Label)) :
      Term Name Label
  /-- Explicit substitution `M⦃N/x⦄` (runtime construct). -/
  | esub (body replacement : Term Name Label) (var : Name) : Term Name Label
  /-- Runtime send application `send'(M, N)`. -/
  | sendp (msg chan : Term Name Label) : Term Name Label

namespace Term

/-- Unit value `Term.unit` provides a canonical `Inhabited` instance. -/
instance instInhabited {Name : Type u} {Label : Type v} : Inhabited (Term Name Label) := ⟨.unit⟩

/-- `Term` is nontrivial since `.unit ≠ .newChan`. -/
instance instNontrivial {Name : Type u} {Label : Type v} : Nontrivial (Term Name Label) :=
  ⟨⟨.unit, .newChan, fun h ↦ by cases h⟩⟩

/-! ### Source Terms and Derived `let`-Binding -/

mutual
  /-- Predicate characterizing pure source terms free of runtime `esub` and `sendp` nodes. -/
  def IsSourceTerm {Name : Type u} {Label : Type v} : Term Name Label → Prop
    | .var _ | .unit | .newChan => True
    | .lam _ M | .spawn M | .send M | .recv M | .select _ M => M.IsSourceTerm
    | .app M N | .pair M N | .letPair _ _ M N => M.IsSourceTerm ∧ N.IsSourceTerm
    | .case M bs => M.IsSourceTerm ∧ isSourceBranches bs
    | .esub _ _ _ | .sendp _ _ => False

  private def isSourceBranches {Name : Type u} {Label : Type v} :
      List (Label × Term Name Label) → Prop
    | [] => True
    | (_, M) :: bs => M.IsSourceTerm ∧ isSourceBranches bs
end

private theorem isSourceBranches_iff {Name : Type u} {Label : Type v}
    (bs : List (Label × Term Name Label)) :
    isSourceBranches bs ↔ ∀ p ∈ bs, p.2.IsSourceTerm := by
  induction bs with
  | nil => simp [isSourceBranches]
  | cons p bs ih => rcases p with ⟨ℓ, M⟩; simp [isSourceBranches, ih]

/-- Variables are source terms. -/
@[simp] theorem isSourceTerm_var {Name : Type u} {Label : Type v} (x : Name) :
    (Term.var x : Term Name Label).IsSourceTerm := by
  rw [IsSourceTerm]; trivial

/-- The unit term is a source term. -/
@[simp] theorem isSourceTerm_unit {Name : Type u} {Label : Type v} :
    (Term.unit : Term Name Label).IsSourceTerm := by
  rw [IsSourceTerm]; trivial

/-- `newChan` is a source term. -/
@[simp] theorem isSourceTerm_newChan {Name : Type u} {Label : Type v} :
    (Term.newChan : Term Name Label).IsSourceTerm := by
  rw [IsSourceTerm]; trivial

/-- A `λ`-abstraction is a source term iff its body is a source term. -/
@[simp] theorem isSourceTerm_lam {Name : Type u} {Label : Type v} (x : Name)
    (M : Term Name Label) : (Term.lam x M).IsSourceTerm ↔ M.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `spawn M` is a source term iff `M` is a source term. -/
@[simp] theorem isSourceTerm_spawn {Name : Type u} {Label : Type v} (M : Term Name Label) :
    (Term.spawn M).IsSourceTerm ↔ M.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `send M` is a source term iff `M` is a source term. -/
@[simp] theorem isSourceTerm_send {Name : Type u} {Label : Type v} (M : Term Name Label) :
    (Term.send M).IsSourceTerm ↔ M.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `recv M` is a source term iff `M` is a source term. -/
@[simp] theorem isSourceTerm_recv {Name : Type u} {Label : Type v} (M : Term Name Label) :
    (Term.recv M).IsSourceTerm ↔ M.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `select ℓ M` is a source term iff `M` is a source term. -/
@[simp] theorem isSourceTerm_select {Name : Type u} {Label : Type v} (ℓ : Label)
    (M : Term Name Label) : (Term.select ℓ M).IsSourceTerm ↔ M.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `app M N` is a source term iff both `M` and `N` are source terms. -/
@[simp] theorem isSourceTerm_app {Name : Type u} {Label : Type v} (M N : Term Name Label) :
    (Term.app M N).IsSourceTerm ↔ M.IsSourceTerm ∧ N.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `pair M N` is a source term iff both components are source terms. -/
@[simp] theorem isSourceTerm_pair {Name : Type u} {Label : Type v} (M N : Term Name Label) :
    (Term.pair M N).IsSourceTerm ↔ M.IsSourceTerm ∧ N.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `letPair x y M N` is a source term iff both `M` and `N` are source terms. -/
@[simp] theorem isSourceTerm_letPair {Name : Type u} {Label : Type v} (x y : Name)
    (M N : Term Name Label) :
    (Term.letPair x y M N).IsSourceTerm ↔ M.IsSourceTerm ∧ N.IsSourceTerm := by
  rw [IsSourceTerm]

/-- `case M bs` is a source term iff `M` and every branch term are source terms. -/
@[simp] theorem isSourceTerm_case {Name : Type u} {Label : Type v} (M : Term Name Label)
    (bs : List (Label × Term Name Label)) :
    (Term.case M bs).IsSourceTerm ↔ M.IsSourceTerm ∧ ∀ p ∈ bs, p.2.IsSourceTerm := by
  rw [IsSourceTerm, isSourceBranches_iff]

/-- Explicit substitutions are not source terms. -/
@[simp] theorem not_isSourceTerm_esub {Name : Type u} {Label : Type v} (M N : Term Name Label)
    (x : Name) : ¬ (Term.esub M N x).IsSourceTerm := by
  rw [IsSourceTerm]; exact id

/-- Runtime `sendp` nodes are not source terms. -/
@[simp] theorem not_isSourceTerm_sendp {Name : Type u} {Label : Type v}
    (M N : Term Name Label) : ¬ (Term.sendp M N).IsSourceTerm := by
  rw [IsSourceTerm]; exact id

/-- Derived `let x = M in N` binding encoded as `(λx.N) M`. -/
def letIn {Name : Type u} {Label : Type v} (x : Name) (M N : Term Name Label) :
    Term Name Label :=
  .app (.lam x N) M

/-- Definitional expansion of `Term.letIn`. -/
theorem letIn_def {Name : Type u} {Label : Type v} (x : Name) (M N : Term Name Label) :
    Term.letIn x M N = .app (.lam x N) M := by
  rw [letIn]

/-- `letIn x M N` is a source term iff `M` and `N` are source terms. -/
@[simp] theorem isSourceTerm_letIn {Name : Type u} {Label : Type v} (x : Name)
    (M N : Term Name Label) :
    (Term.letIn x M N).IsSourceTerm ↔ M.IsSourceTerm ∧ N.IsSourceTerm := by
  simp [letIn_def, and_comm]

/-! ### Structural Size and Strong Induction -/

mutual
  /-- Structural AST size of a term, strictly positive on every term. -/
  def size {Name : Type u} {Label : Type v} : Term Name Label → ℕ
    | .var _ | .unit | .newChan => 1
    | .lam _ M | .spawn M | .send M | .recv M | .select _ M => 1 + M.size
    | .app M N | .pair M N | .letPair _ _ M N | .esub M N _ | .sendp M N =>
      1 + M.size + N.size
    | .case M bs => 1 + M.size + sizeBranches bs

  private def sizeBranches {Name : Type u} {Label : Type v} :
      List (Label × Term Name Label) → ℕ
    | [] => 0
    | (_, M) :: bs => M.size + sizeBranches bs
end

private theorem sizeBranches_eq_foldr {Name : Type u} {Label : Type v}
    (bs : List (Label × Term Name Label)) :
    sizeBranches bs = bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  induction bs with
  | nil => rfl
  | cons p bs ih => rcases p with ⟨ℓ, N⟩; simp [sizeBranches, ih]

/-- Definitional expansion of `Term.size`. -/
theorem size_def {Name : Type u} {Label : Type v} (M : Term Name Label) :
    M.size = match M with
      | .var _ | .unit | .newChan => 1
      | .lam _ M' | .spawn M' | .send M' | .recv M' | .select _ M' => 1 + M'.size
      | .app M' N' | .pair M' N' | .letPair _ _ M' N' | .esub M' N' _ | .sendp M' N' =>
        1 + M'.size + N'.size
      | .case M' bs => 1 + M'.size + bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  cases M with
  | case M' bs => simp [size, sizeBranches_eq_foldr]
  | var | unit | newChan | lam | spawn | send | recv | select | app | pair | letPair | esub |
    sendp => rw [size]

@[simp] theorem size_var {Name : Type u} {Label : Type v} (x : Name) :
    (Term.var x : Term Name Label).size = 1 := by rw [size]

@[simp] theorem size_unit {Name : Type u} {Label : Type v} :
    (Term.unit : Term Name Label).size = 1 := by rw [size]

@[simp] theorem size_newChan {Name : Type u} {Label : Type v} :
    (Term.newChan : Term Name Label).size = 1 := by rw [size]

@[simp] theorem size_lam {Name : Type u} {Label : Type v} (x : Name)
    (M : Term Name Label) : (Term.lam x M).size = 1 + M.size := by rw [size]

@[simp] theorem size_spawn {Name : Type u} {Label : Type v} (M : Term Name Label) :
    (Term.spawn M).size = 1 + M.size := by rw [size]

@[simp] theorem size_send {Name : Type u} {Label : Type v} (M : Term Name Label) :
    (Term.send M).size = 1 + M.size := by rw [size]

@[simp] theorem size_recv {Name : Type u} {Label : Type v} (M : Term Name Label) :
    (Term.recv M).size = 1 + M.size := by rw [size]

@[simp] theorem size_select {Name : Type u} {Label : Type v} (ℓ : Label)
    (M : Term Name Label) : (Term.select ℓ M).size = 1 + M.size := by rw [size]

@[simp] theorem size_app {Name : Type u} {Label : Type v} (M N : Term Name Label) :
    (Term.app M N).size = 1 + M.size + N.size := by rw [size]

@[simp] theorem size_pair {Name : Type u} {Label : Type v} (M N : Term Name Label) :
    (Term.pair M N).size = 1 + M.size + N.size := by rw [size]

@[simp] theorem size_letPair {Name : Type u} {Label : Type v} (x y : Name)
    (M N : Term Name Label) : (Term.letPair x y M N).size = 1 + M.size + N.size := by rw [size]

@[simp] theorem size_esub {Name : Type u} {Label : Type v} (M N : Term Name Label)
    (x : Name) : (Term.esub M N x).size = 1 + M.size + N.size := by rw [size]

@[simp] theorem size_sendp {Name : Type u} {Label : Type v} (M N : Term Name Label) :
    (Term.sendp M N).size = 1 + M.size + N.size := by rw [size]

@[simp] theorem size_case {Name : Type u} {Label : Type v} (M : Term Name Label)
    (bs : List (Label × Term Name Label)) :
    (Term.case M bs).size = 1 + M.size + bs.foldr (fun p acc ↦ p.2.size + acc) 0 :=
  size_def (.case M bs)

/-- Every Concurrent GV term has strictly positive structural size. -/
theorem size_pos {Name : Type u} {Label : Type v} (M : Term Name Label) : 0 < M.size := by
  cases M <;> simp <;> omega

private theorem size_le_foldr {Name : Type u} {Label : Type v}
    {p : Label × Term Name Label} {bs : List (Label × Term Name Label)} (hp : p ∈ bs) :
    p.2.size ≤ bs.foldr (fun q acc ↦ q.2.size + acc) 0 := by
  induction bs with
  | nil => cases hp
  | cons q bs' ih =>
    rcases q with ⟨ℓ, N⟩
    simp only [List.mem_cons] at hp
    simp only [List.foldr_cons]
    rcases hp with rfl | hmem
    · dsimp; omega
    · exact Nat.le_trans (ih hmem) (by omega)

/-- Any branch continuation has strictly smaller AST size than the enclosing `case` term. -/
theorem size_lt_case_of_mem {Name : Type u} {Label : Type v} {M : Term Name Label}
    {p : Label × Term Name Label} {bs : List (Label × Term Name Label)} (hp : p ∈ bs) :
    p.2.size < (Term.case M bs).size := by
  have := size_le_foldr hp
  simp; omega

private theorem size_rec_aux {Name : Type u} {Label : Type v} {P : Term Name Label → Prop}
    (h : ∀ M, (∀ N, N.size < M.size → P N) → P M) (n : ℕ) :
    ∀ M, M.size ≤ n → P M := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hM
    exact h M fun N hNM ↦ ih N.size (lt_of_lt_of_le hNM hM) N (Nat.le_refl _)

/-- Strong induction principle on `Term` well-founded by `Term.size`. -/
theorem size_rec {Name : Type u} {Label : Type v} {P : Term Name Label → Prop}
    (h : ∀ M, (∀ N, N.size < M.size → P N) → P M) (M : Term Name Label) : P M :=
  size_rec_aux h M.size M (Nat.le_refl _)

/-! ### Free Names -/

mutual
  /-- Finset of free names occurring in a term. -/
  def fn {Name : Type u} {Label : Type v} [DecidableEq Name] : Term Name Label → Finset Name
    | .var x => {x}
    | .unit | .newChan => ∅
    | .lam x M => M.fn.erase x
    | .spawn M | .send M | .recv M | .select _ M => M.fn
    | .app M N | .pair M N | .sendp M N => M.fn ∪ N.fn
    | .letPair x y M N => M.fn ∪ ((N.fn.erase x).erase y)
    | .case M bs => M.fn ∪ fnBranches bs
    | .esub M N x => (M.fn.erase x) ∪ N.fn

  private def fnBranches {Name : Type u} {Label : Type v} [DecidableEq Name] :
      List (Label × Term Name Label) → Finset Name
    | [] => ∅
    | (_, M) :: bs => M.fn ∪ fnBranches bs
end

private theorem fnBranches_eq_foldr {Name : Type u} {Label : Type v} [DecidableEq Name]
    (bs : List (Label × Term Name Label)) :
    fnBranches bs = bs.foldr (fun p acc ↦ p.2.fn ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons p bs ih => rcases p with ⟨ℓ, N⟩; simp [fnBranches, ih]

/-- Definitional unfolding of `Term.fn`. -/
theorem fn_def {Name : Type u} {Label : Type v} [DecidableEq Name] (M : Term Name Label) :
    M.fn = match M with
      | .var x => {x}
      | .unit | .newChan => ∅
      | .lam x M' => M'.fn.erase x
      | .spawn M' | .send M' | .recv M' | .select _ M' => M'.fn
      | .app M' N' | .pair M' N' | .sendp M' N' => M'.fn ∪ N'.fn
      | .letPair x y M' N' => M'.fn ∪ ((N'.fn.erase x).erase y)
      | .case M' bs => M'.fn ∪ bs.foldr (fun p acc ↦ p.2.fn ∪ acc) ∅
      | .esub M' N' x => (M'.fn.erase x) ∪ N'.fn := by
  cases M with
  | case M' bs => simp [fn, fnBranches_eq_foldr]
  | var | unit | newChan | lam | spawn | send | recv | select | app | pair | letPair | esub |
    sendp => rw [fn]

@[simp] theorem fn_var {Name : Type u} {Label : Type v} [DecidableEq Name] (x : Name) :
    (Term.var x : Term Name Label).fn = {x} := by rw [fn]

@[simp] theorem fn_unit {Name : Type u} {Label : Type v} [DecidableEq Name] :
    (Term.unit : Term Name Label).fn = ∅ := by rw [fn]

@[simp] theorem fn_newChan {Name : Type u} {Label : Type v} [DecidableEq Name] :
    (Term.newChan : Term Name Label).fn = ∅ := by rw [fn]

@[simp] theorem fn_lam {Name : Type u} {Label : Type v} [DecidableEq Name] (x : Name)
    (M : Term Name Label) : (Term.lam x M).fn = M.fn.erase x := by rw [fn]

@[simp] theorem fn_spawn {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M : Term Name Label) : (Term.spawn M).fn = M.fn := by rw [fn]

@[simp] theorem fn_send {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M : Term Name Label) : (Term.send M).fn = M.fn := by rw [fn]

@[simp] theorem fn_recv {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M : Term Name Label) : (Term.recv M).fn = M.fn := by rw [fn]

@[simp] theorem fn_select {Name : Type u} {Label : Type v} [DecidableEq Name] (ℓ : Label)
    (M : Term Name Label) : (Term.select ℓ M).fn = M.fn := by rw [fn]

@[simp] theorem fn_app {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M N : Term Name Label) : (Term.app M N).fn = M.fn ∪ N.fn := by rw [fn]

@[simp] theorem fn_pair {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M N : Term Name Label) : (Term.pair M N).fn = M.fn ∪ N.fn := by rw [fn]

@[simp] theorem fn_letPair {Name : Type u} {Label : Type v} [DecidableEq Name] (x y : Name)
    (M N : Term Name Label) :
    (Term.letPair x y M N).fn = M.fn ∪ ((N.fn.erase x).erase y) := by rw [fn]

@[simp] theorem fn_case {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M : Term Name Label) (bs : List (Label × Term Name Label)) :
    (Term.case M bs).fn = M.fn ∪ bs.foldr (fun p acc ↦ p.2.fn ∪ acc) ∅ :=
  fn_def (.case M bs)

@[simp] theorem fn_esub {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M N : Term Name Label) (x : Name) :
    (Term.esub M N x).fn = (M.fn.erase x) ∪ N.fn := by rw [fn]

@[simp] theorem fn_sendp {Name : Type u} {Label : Type v} [DecidableEq Name]
    (M N : Term Name Label) : (Term.sendp M N).fn = M.fn ∪ N.fn := by rw [fn]

@[simp] theorem fn_letIn {Name : Type u} {Label : Type v} [DecidableEq Name] (x : Name)
    (M N : Term Name Label) : (Term.letIn x M N).fn = N.fn.erase x ∪ M.fn := by
  simp [letIn_def]

/-- Membership in the union of free names over a branch list. -/
theorem mem_foldr_fn_iff {Name : Type u} {Label : Type v} [DecidableEq Name]
    (bs : List (Label × Term Name Label)) (z : Name) :
    z ∈ bs.foldr (fun p acc ↦ p.2.fn ∪ acc) ∅ ↔ ∃ p ∈ bs, z ∈ p.2.fn := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-! ### Bijective Name Permutations -/

mutual
  /-- Bijective name permutation applied uniformly to free and bound names of a term. -/
  def perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
      Term Name Label → Term Name Label
    | .var x => .var (π x)
    | .unit => .unit
    | .newChan => .newChan
    | .lam x M => .lam (π x) (M.perm π)
    | .spawn M => .spawn (M.perm π)
    | .send M => .send (M.perm π)
    | .recv M => .recv (M.perm π)
    | .select ℓ M => .select ℓ (M.perm π)
    | .app M N => .app (M.perm π) (N.perm π)
    | .pair M N => .pair (M.perm π) (N.perm π)
    | .letPair x y M N => .letPair (π x) (π y) (M.perm π) (N.perm π)
    | .case M bs => .case (M.perm π) (permBranches π bs)
    | .esub M N x => .esub (M.perm π) (N.perm π) (π x)
    | .sendp M N => .sendp (M.perm π) (N.perm π)

  private def permBranches {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
      List (Label × Term Name Label) → List (Label × Term Name Label)
    | [] => []
    | (ℓ, M) :: bs => (ℓ, M.perm π) :: permBranches π bs
end

private theorem permBranches_eq_map {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (bs : List (Label × Term Name Label)) :
    permBranches π bs = bs.map (Prod.map id (perm π)) := by
  induction bs with
  | nil => rfl
  | cons p bs ih => rcases p with ⟨ℓ, M⟩; simp [permBranches, ih]

/-- Definitional unfolding of `Term.perm`. -/
theorem perm_def {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (M : Term Name Label) :
    M.perm π = match M with
      | .var x => .var (π x)
      | .unit => .unit
      | .newChan => .newChan
      | .lam x M' => .lam (π x) (M'.perm π)
      | .spawn M' => .spawn (M'.perm π)
      | .send M' => .send (M'.perm π)
      | .recv M' => .recv (M'.perm π)
      | .select ℓ M' => .select ℓ (M'.perm π)
      | .app M' N' => .app (M'.perm π) (N'.perm π)
      | .pair M' N' => .pair (M'.perm π) (N'.perm π)
      | .letPair x y M' N' => .letPair (π x) (π y) (M'.perm π) (N'.perm π)
      | .case M' bs => .case (M'.perm π) (bs.map (Prod.map id (perm π)))
      | .esub M' N' x => .esub (M'.perm π) (N'.perm π) (π x)
      | .sendp M' N' => .sendp (M'.perm π) (N'.perm π) := by
  cases M with
  | case M' bs => simp [perm, permBranches_eq_map]
  | var | unit | newChan | lam | spawn | send | recv | select | app | pair | letPair | esub |
    sendp => rw [perm]

@[simp] theorem perm_var {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (x : Name) :
    (Term.var x : Term Name Label).perm π = .var (π x) := by rw [perm]

@[simp] theorem perm_unit {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    (Term.unit : Term Name Label).perm π = .unit := by rw [perm]

@[simp] theorem perm_newChan {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) :
    (Term.newChan : Term Name Label).perm π = .newChan := by rw [perm]

@[simp] theorem perm_lam {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (x : Name)
    (M : Term Name Label) : (Term.lam x M).perm π = .lam (π x) (M.perm π) := by rw [perm]

@[simp] theorem perm_spawn {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (Term.spawn M).perm π = .spawn (M.perm π) := by rw [perm]

@[simp] theorem perm_send {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (Term.send M).perm π = .send (M.perm π) := by rw [perm]

@[simp] theorem perm_recv {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (Term.recv M).perm π = .recv (M.perm π) := by rw [perm]

@[simp] theorem perm_select {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (ℓ : Label)
    (M : Term Name Label) : (Term.select ℓ M).perm π = .select ℓ (M.perm π) := by rw [perm]

@[simp] theorem perm_app {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M N : Term Name Label) : (Term.app M N).perm π = .app (M.perm π) (N.perm π) := by
  rw [perm]

@[simp] theorem perm_pair {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M N : Term Name Label) : (Term.pair M N).perm π = .pair (M.perm π) (N.perm π) := by
  rw [perm]

@[simp] theorem perm_letPair {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (x y : Name) (M N : Term Name Label) :
    (Term.letPair x y M N).perm π = .letPair (π x) (π y) (M.perm π) (N.perm π) := by rw [perm]

@[simp] theorem perm_case {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) (bs : List (Label × Term Name Label)) :
    (Term.case M bs).perm π = .case (M.perm π) (bs.map (Prod.map id (perm π))) :=
  perm_def π (.case M bs)

@[simp] theorem perm_esub {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M N : Term Name Label) (x : Name) :
    (Term.esub M N x).perm π = .esub (M.perm π) (N.perm π) (π x) := by rw [perm]

@[simp] theorem perm_sendp {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M N : Term Name Label) :
    (Term.sendp M N).perm π = .sendp (M.perm π) (N.perm π) := by rw [perm]

@[simp] theorem perm_letIn {Name : Type u} {Label : Type v} (π : Equiv.Perm Name) (x : Name)
    (M N : Term Name Label) :
    (Term.letIn x M N).perm π = .letIn (π x) (M.perm π) (N.perm π) := by
  simp [letIn_def]

/-- The identity permutation leaves every term unchanged. -/
@[simp]
theorem perm_one {Name : Type u} {Label : Type v} (M : Term Name Label) : M.perm 1 = M := by
  induction M using size_rec with
  | h M ih =>
    cases M with
    | var | unit | newChan => simp
    | lam _ M' | spawn M' | send M' | recv M' | select _ M' => simp [ih M' (by simp)]
    | app M₁ M₂ | pair M₁ M₂ | letPair _ _ M₁ M₂ | esub M₁ M₂ _ | sendp M₁ M₂ =>
      simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
    | case M' bs =>
      simp only [perm_case, Term.case.injEq]
      refine ⟨ih M' (by simp; omega), (List.map_congr_left fun p hp ↦ ?_).trans (List.map_id bs)⟩
      rcases p with ⟨ℓ, N⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq, true_and]
      exact ih N (size_lt_case_of_mem hp)

/-- Permutation composition acts functorially on terms. -/
theorem perm_mul {Name : Type u} {Label : Type v} (π₁ π₂ : Equiv.Perm Name)
    (M : Term Name Label) : M.perm (π₁ * π₂) = (M.perm π₂).perm π₁ := by
  induction M using size_rec with
  | h M ih =>
    cases M with
    | var | unit | newChan => simp
    | lam _ M' | spawn M' | send M' | recv M' | select _ M' => simp [ih M' (by simp)]
    | app M₁ M₂ | pair M₁ M₂ | letPair _ _ M₁ M₂ | esub M₁ M₂ _ | sendp M₁ M₂ =>
      simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
    | case M' bs =>
      simp only [perm_case, List.map_map, Term.case.injEq]
      refine ⟨ih M' (by simp; omega), List.map_congr_left fun p hp ↦ ?_⟩
      rcases p with ⟨ℓ, N⟩
      simp [ih N (size_lt_case_of_mem hp)]

/-- Applying `π⁻¹` cancels `π` on terms. -/
@[simp]
theorem perm_inv_perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (M.perm π).perm π⁻¹ = M := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on terms. -/
@[simp]
theorem perm_perm_inv {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (M.perm π⁻¹).perm π = M := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

private theorem size_foldr_perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (bs : List (Label × Term Name Label))
    (ih : ∀ p ∈ bs, (p.2.perm π).size = p.2.size) :
    (bs.map (Prod.map id (perm π))).foldr (fun p acc ↦ p.2.size + acc) 0 =
      bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  induction bs with
  | nil => rfl
  | cons p bs' ihbs =>
    rcases p with ⟨ℓ, N⟩
    simp only [List.map_cons, Prod.map_apply, List.foldr_cons]
    rw [ih (ℓ, N) (by simp), ihbs (fun q hq ↦ ih q (by simp [hq]))]

/-- Name permutations preserve structural AST size. -/
@[simp]
theorem size_perm {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (M.perm π).size = M.size := by
  induction M using size_rec with
  | h M ih =>
    cases M with
    | var | unit | newChan => simp
    | lam _ M' | spawn M' | send M' | recv M' | select _ M' => simp [ih M' (by simp)]
    | app M₁ M₂ | pair M₁ M₂ | letPair _ _ M₁ M₂ | esub M₁ M₂ _ | sendp M₁ M₂ =>
      simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
    | case M' bs =>
      simp only [perm_case, size_case]
      rw [ih M' (by simp; omega), size_foldr_perm π bs fun p hp ↦ ih p.2 (size_lt_case_of_mem hp)]

/-- Name permutations map the free-name finset via `π`. -/
theorem fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name] (π : Equiv.Perm Name)
    (M : Term Name Label) : (M.perm π).fn = M.fn.map π.toEmbedding := by
  induction M using size_rec with
  | h M ih =>
    cases M with
    | var | unit | newChan => simp
    | lam x M' =>
      simp only [perm_lam, fn_lam, ih M' (by simp)]
      ext z
      simp
    | spawn M' | send M' | recv M' | select _ M' => simp [ih M' (by simp)]
    | app M₁ M₂ | pair M₁ M₂ | sendp M₁ M₂ =>
      simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega), Finset.map_union]
    | letPair x y M₁ M₂ =>
      simp only [perm_letPair, fn_letPair, ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
      ext z
      simp [Equiv.symm_apply_eq]
    | esub M₁ M₂ x =>
      simp only [perm_esub, fn_esub, ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
      ext z
      simp [Equiv.symm_apply_eq]
    | case M' bs =>
      simp only [perm_case, fn_case, ih M' (by simp; omega)]
      ext z
      simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, mem_foldr_fn_iff]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨p, hp, hzp⟩)
        · exact ⟨u, Or.inl hu, rfl⟩
        · obtain ⟨⟨ℓ, N⟩, hmem, rfl⟩ := List.mem_map.mp hp
          simp only [Prod.map_snd] at hzp
          have ihN := ih N (size_lt_case_of_mem hmem)
          rw [ihN] at hzp
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzp
          exact ⟨u, Or.inr ⟨(ℓ, N), hmem, hu⟩, rfl⟩
      · rintro ⟨u, hu | ⟨p, hp, hup⟩, rfl⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · refine Or.inr ⟨(p.1, p.2.perm π), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
          rw [ih p.2 (size_lt_case_of_mem hp)]
          exact Finset.mem_map.mpr ⟨u, hup, rfl⟩

/-- Membership of `z` in free names after permutation `π` equates to `π⁻¹ z` before `π`. -/
@[simp] theorem mem_fn_perm {Name : Type u} {Label : Type v} [DecidableEq Name]
    (π : Equiv.Perm Name) (M : Term Name Label) (z : Name) :
    z ∈ (M.perm π).fn ↔ π⁻¹ z ∈ M.fn := by
  rw [fn_perm]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨u, hu, huz⟩ ↦ by subst huz; simpa using hu, fun h ↦ ⟨π⁻¹ z, h, by simp⟩⟩

/-- Conjugation equivariance of swapping names with an arbitrary permutation `π`. -/
theorem perm_swap_conj {Name : Type u} {Label : Type v} [DecidableEq Name]
    (π : Equiv.Perm Name) (x z : Name) (M : Term Name Label) :
    (M.perm (Equiv.swap x z)).perm π = (M.perm π).perm (Equiv.swap (π x) (π z)) := by
  rw [← perm_mul, ← perm_mul]
  congr 1
  ext u
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [π.injective.eq_iff]

end Term

end ConcurrentGV
