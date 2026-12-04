/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-!
# First-Order Terms, Positions, Contexts, and Most General Unifiers

This module develops foundational syntactic infrastructure for first-order term rewriting over
Mathlib's `FirstOrder.Language.Term` (`L.Term V`), proved unconditionally under standard Lean
axioms:

1. **Sizes, variable multiplicities, and linearity**: total symbol size `termSize`, variable
   occurrence multiplicity `varCount`, and term linearity `IsLinear`, together with monotonicity
   and substitution-scaling laws.
2. **Positions, subterm lookup, and single-hole contexts**: tree positions `List ℕ`, subterm
   retrieval `subtermAt`, subterm replacement `replaceAt`, inductive single-hole contexts
   `Context`, and the bridge identifying `replaceAt` with `Context.fill` as well as commutation of
   non-variable-position surgery with substitution.
3. **Substitutions and Robinson's Unification Theorem**: substitution composition `substComp`,
   single-variable updates `singleSubst`, relative generality `MoreGeneralOn`, unifiers
   `IsUnifier`, reproductive/most general unifiers `IsMGU`, occurs-check impossibility via
   `termSize`, and a terminating Martelli–Montanari / Robinson unification algorithm `unifyEqs`
   and `mgu` with full soundness, completeness, idempotence, and MGU universality.

## Main definitions

* `PaperLib.TermRewriting.IsVar`, `PaperLib.TermRewriting.termSize`,
  `PaperLib.TermRewriting.varCount`, `PaperLib.TermRewriting.IsLinear`: syntactic shape, size,
  variable multiplicity, and linearity of first-order terms.
* `PaperLib.TermRewriting.subtermAt`, `PaperLib.TermRewriting.replaceAt`,
  `PaperLib.TermRewriting.Context`, `PaperLib.TermRewriting.Context.fill`,
  `PaperLib.TermRewriting.contextAt`: positions, subterm extraction/replacement, and single-hole
  contexts.
* `PaperLib.TermRewriting.substComp`, `PaperLib.TermRewriting.singleSubst`,
  `PaperLib.TermRewriting.MoreGeneralOn`, `PaperLib.TermRewriting.IsUnifier`,
  `PaperLib.TermRewriting.IsMGU`, `PaperLib.TermRewriting.unifyEqs`,
  `PaperLib.TermRewriting.mgu`: substitution algebra and computable most general unifiers.

## Main results

* `PaperLib.TermRewriting.contextAt_fill_eq_replaceAt`,
  `PaperLib.TermRewriting.subtermAt_subst_of_not_isVar`,
  `PaperLib.TermRewriting.replaceAt_subst_of_not_isVar`: equivalence between position surgery and
  context filling, and commutation with substitution at non-variable positions.
* `PaperLib.TermRewriting.not_unifiable_of_mem_varFinset`: occurs-check obstruction for unifying a
  variable with a compound term properly containing it.
* `PaperLib.TermRewriting.mgu_isMGU_of_eq_some`,
  `PaperLib.TermRewriting.exists_mgu_of_isUnifier`,
  `PaperLib.TermRewriting.mgu_idempotent_of_eq_some`: Robinson's unification theorem yielding
  computable, idempotent, reproductive most general unifiers.

## References

* [F. Baader and T. Nipkow, *Term Rewriting and All That*][baadernipkow1998] (1998), Cambridge
  University Press, Ch. 3–4, ISBN 978-0-521-45520-6, doi:10.1017/CBO9781139172752.
* [J. A. Robinson, *A machine-oriented logic based on the resolution principle*][robinson1965]
  (1965), Journal of the ACM 12(1):23–41, doi:10.1145/321250.321253.
* [A. Martelli and U. Montanari, *An efficient unification algorithm*][martellimontanari1982]
  (1982), ACM Transactions on Programming Languages and Systems 4(2):258–282,
  doi:10.1145/357162.357169.

## Tags

term rewriting, first-order terms, contexts, positions, substitutions, unification, most general
unifier
-/

public section

namespace PaperLib

namespace TermRewriting

open FirstOrder FirstOrder.Language

section Syntax

variable {L : Language} {V W U : Type*}

/-- Predicate asserting that a first-order term is a variable node. -/
@[expose]
def IsVar : L.Term V → Prop
  | .var _ => True
  | .func _ _ => False

/-- Computable decidability of `IsVar`. -/
instance instDecidablePredIsVar : DecidablePred (IsVar (L := L) (V := V))
  | .var _ => isTrue (by simp [IsVar])
  | .func _ _ => isFalse (by simp [IsVar])

@[simp]
theorem isVar_var (x : V) : IsVar (Term.var x : L.Term V) := by
  simp [IsVar]

@[simp]
theorem not_isVar_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    ¬ IsVar (Term.func f ts) := by
  simp [IsVar]

theorem not_isVar_iff_exists_func (t : L.Term V) :
    ¬ IsVar t ↔ ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term V), t = .func f ts := by
  cases t with
  | var x => simp
  | func f ts => exact ⟨fun _ ↦ ⟨_, f, ts, rfl⟩, fun _ ↦ not_isVar_func f ts⟩

/-- Total symbol/variable node count of a first-order term `t : L.Term V`. -/
@[expose]
def termSize : L.Term V → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)

@[simp]
theorem termSize_var (x : V) : termSize (Term.var x : L.Term V) = 1 := by
  rfl

@[simp]
theorem termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    termSize (Term.func f ts) = 1 + ∑ i, termSize (ts i) := by
  rfl

/-- Every first-order term has positive size. -/
theorem termSize_pos (t : L.Term V) : 0 < termSize t := by
  cases t with
  | var _ => simp
  | func _ _ => simp only [termSize_func]; omega

/-- Every immediate argument of a function-application term has strictly smaller `termSize`. -/
theorem termSize_arg_lt {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    termSize (ts i) < termSize (Term.func f ts) := by
  have hle : termSize (ts i) ≤ ∑ j, termSize (ts j) :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (termSize (ts j))) (Finset.mem_univ i)
  simp only [termSize_func]
  omega

/-- Applying any substitution never decreases `termSize`. -/
theorem termSize_le_termSize_subst (t : L.Term V) (σ : V → L.Term W) :
    termSize t ≤ termSize (t.subst σ) := by
  induction t with
  | var x => exact termSize_pos (σ x)
  | func f ts ih =>
    simp only [Term.subst, termSize_func]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ ih i) 1

/-- Number of occurrences of variable `x` in `t`. -/
@[expose]
def varCount [DecidableEq V] (x : V) : L.Term V → ℕ
  | .var y => if y = x then 1 else 0
  | .func _ ts => ∑ i, varCount x (ts i)

theorem varCount_var [DecidableEq V] (x y : V) :
    varCount x (Term.var y : L.Term V) = if y = x then 1 else 0 :=
  rfl

@[simp]
theorem varCount_var_self [DecidableEq V] (x : V) :
    varCount x (Term.var x : L.Term V) = 1 := by
  simp [varCount]

theorem varCount_var_of_ne [DecidableEq V] {x y : V} (h : y ≠ x) :
    varCount x (Term.var y : L.Term V) = 0 := by
  simp [varCount, h]

@[simp]
theorem varCount_func [DecidableEq V] (x : V) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term V) :
    varCount x (Term.func f ts) = ∑ i, varCount x (ts i) := by
  rfl

/-- A variable belongs to `t.varFinset` if and only if its occurrence count in `t` is positive. -/
theorem mem_varFinset_iff_varCount_pos [DecidableEq V] {x : V} {t : L.Term V} :
    x ∈ t.varFinset ↔ 0 < varCount x t := by
  induction t with
  | var y =>
    by_cases h : x = y <;> simp [varCount, h, eq_comm]
  | func f ts ih =>
    simp [Term.varFinset, varCount_func, Finset.sum_pos_iff, ih]

theorem varCount_eq_zero_of_notMem_varFinset [DecidableEq V] {x : V} {t : L.Term V}
    (hx : x ∉ t.varFinset) : varCount x t = 0 := by
  rw [mem_varFinset_iff_varCount_pos] at hx
  omega

/-- A term is *linear* when every variable occurs in it at most once. -/
@[expose]
def IsLinear [DecidableEq V] (t : L.Term V) : Prop :=
  ∀ x : V, varCount x t ≤ 1

theorem isLinear_iff_forall_mem_varFinset [DecidableEq V] (t : L.Term V) :
    IsLinear t ↔ ∀ x ∈ t.varFinset, varCount x t ≤ 1 := by
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  by_cases hx : x ∈ t.varFinset
  · exact h x hx
  · rw [varCount_eq_zero_of_notMem_varFinset hx]
    exact Nat.zero_le 1

/-- Computable decidability of `IsLinear`. -/
instance instDecidablePredIsLinear [DecidableEq V] :
    DecidablePred (IsLinear (L := L) (V := V)) := fun t ↦
  decidable_of_iff (∀ x ∈ t.varFinset, varCount x t ≤ 1)
    (isLinear_iff_forall_mem_varFinset t).symm

/-- Substituting `Term.var` is the identity on terms. -/
@[simp]
theorem subst_var (t : L.Term V) : t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Associativity of first-order term substitution. -/
theorem subst_subst (t : L.Term V) (σ : V → L.Term W) (τ : W → L.Term U) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Two substitutions agreeing on `t.varFinset` produce equal substituted terms. -/
theorem subst_congr_varFinset [DecidableEq V] {t : L.Term V} {σ τ : V → L.Term W}
    (h : ∀ x ∈ t.varFinset, σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp)
  | func f ts ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    ext i
    exact ih i fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Variables of `t.subst σ` are the union of `(σ x).varFinset` over `x ∈ t.varFinset`. -/
theorem varFinset_subst [DecidableEq V] [DecidableEq W] (t : L.Term V) (σ : V → L.Term W) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun x ↦ (σ x).varFinset := by
  induction t with
  | var x => simp
  | func f ts ih =>
    ext y
    simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, ih]
    exact ⟨fun ⟨i, x, hx, hy⟩ ↦ ⟨x, ⟨i, hx⟩, hy⟩, fun ⟨x, ⟨i, hx⟩, hy⟩ ↦ ⟨i, x, hx, hy⟩⟩

/-- If `x ∈ t.varFinset`, then `termSize (σ x) ≤ termSize (t.subst σ)`. -/
theorem termSize_apply_le_of_mem_varFinset [DecidableEq V] {x : V} {t : L.Term V}
    (hx : x ∈ t.varFinset) (σ : V → L.Term W) :
    termSize (σ x) ≤ termSize (t.subst σ) := by
  induction t with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    rfl
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi⟩
    exact (ih i hi).trans (Nat.le_of_lt (termSize_arg_lt f (fun j ↦ (ts j).subst σ) i))

/-- Occurs-check obstruction: no substitution can identify a variable `x` with a compound term `t`
in which `x` occurs. -/
theorem not_unifiable_of_mem_varFinset [DecidableEq V] {x : V} {t : L.Term V}
    (hnv : ¬ IsVar t) (hx : x ∈ t.varFinset) (σ : V → L.Term W) :
    σ x ≠ t.subst σ := by
  rcases (not_isVar_iff_exists_func t).mp hnv with ⟨n, f, ts, rfl⟩
  simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨i, hi⟩
  have hlt : termSize (σ x) < termSize ((Term.func f ts).subst σ) :=
    (termSize_apply_le_of_mem_varFinset hi σ).trans_lt
      (termSize_arg_lt f (fun j ↦ (ts j).subst σ) i)
  intro heq
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

end Syntax

/-! ### Positions, subterm surgery, and single-hole contexts -/

section PositionsAndContexts

variable {L : Language} {V W : Type*}

/-- Subterm of `t` at tree position `p : List ℕ` (`0`-indexed argument paths), returning `none` if
`p` is out of bounds. -/
@[expose]
def subtermAt : L.Term V → List ℕ → Option (L.Term V)
  | t, [] => some t
  | .var _, _ :: _ => none
  | .func (l := n) _ ts, i :: p =>
    if h : i < n then subtermAt (ts ⟨i, h⟩) p else none

@[simp]
theorem subtermAt_nil (t : L.Term V) : subtermAt t [] = some t := by
  cases t <;> rfl

@[simp]
theorem subtermAt_var_cons (x : V) (i : ℕ) (p : List ℕ) :
    subtermAt (Term.var x : L.Term V) (i :: p) = none := by
  rfl

theorem subtermAt_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V)
    (i : ℕ) (p : List ℕ) :
    subtermAt (Term.func f ts) (i :: p) =
      if h : i < n then subtermAt (ts ⟨i, h⟩) p else none := by
  rfl

/-- Replaces the subterm of `t` at position `p` by `u` (leaving `t` unchanged if `p` is invalid). -/
@[expose]
def replaceAt : L.Term V → List ℕ → L.Term V → L.Term V
  | _, [], u => u
  | .var x, _ :: _, _ => .var x
  | .func (l := n) f ts, i :: p, u =>
    if h : i < n then
      .func f (Function.update ts ⟨i, h⟩ (replaceAt (ts ⟨i, h⟩) p u))
    else
      .func f ts

@[simp]
theorem replaceAt_nil (t u : L.Term V) : replaceAt t [] u = u := by
  cases t <;> rfl

@[simp]
theorem replaceAt_var_cons (x : V) (i : ℕ) (p : List ℕ) (u : L.Term V) :
    replaceAt (Term.var x) (i :: p) u = .var x :=
  rfl

theorem replaceAt_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V)
    (i : ℕ) (p : List ℕ) (u : L.Term V) :
    replaceAt (.func f ts) (i :: p) u =
      if h : i < n then
        .func f (Function.update ts ⟨i, h⟩ (replaceAt (ts ⟨i, h⟩) p u))
      else .func f ts :=
  rfl

/-- Replacing at a valid position `p` places `u` at position `p`. -/
theorem subtermAt_replaceAt {t s : L.Term V} {p : List ℕ} (hp : subtermAt t p = some s)
    (u : L.Term V) : subtermAt (replaceAt t p u) p = some u := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        simp [replaceAt, h, subtermAt_func_cons, ih hp]
      · simp at hp

/-- Replacing a subterm at `p` by itself returns `t`. -/
theorem replaceAt_subtermAt_self {t s : L.Term V} {p : List ℕ} (hp : subtermAt t p = some s) :
    replaceAt t p s = t := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hp
    subst hp
    simp
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        simp [replaceAt, h, ih hp]
      · simp at hp

/-- Consecutive replacements at the same position collapse to the second replacement. -/
theorem replaceAt_replaceAt (t : L.Term V) (p : List ℕ) (u₁ u₂ : L.Term V) :
    replaceAt (replaceAt t p u₁) p u₂ = replaceAt t p u₂ := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | var x => rfl
    | @func n f ts =>
      by_cases h : i < n
      · simp [replaceAt, h, Function.update_idem, ih]
      · simp [replaceAt, h]

/-- Every subterm retrieved by `subtermAt` has variables contained in `t.varFinset`. -/
theorem varFinset_subtermAt_subset [DecidableEq V] {t s : L.Term V} {p : List ℕ}
    (hp : subtermAt t p = some s) : s.varFinset ⊆ t.varFinset := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hp
    subst hp
    exact Finset.Subset.refl _
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        exact (ih hp).trans fun x hx ↦
          Finset.mem_biUnion.mpr ⟨⟨i, h⟩, Finset.mem_univ _, hx⟩
      · simp at hp

/-- Subterm lookup at any valid position of `t` commutes with substitution. -/
theorem subtermAt_subst_of_not_isVar {t s : L.Term V} {p : List ℕ}
    (hp : subtermAt t p = some s) (_hnv : ¬ IsVar s) (σ : V → L.Term W) :
    subtermAt (t.subst σ) p = some (s.subst σ) := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hp
    subst hp
    simp
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        simp [Term.subst, subtermAt_func_cons, h, ih hp]
      · simp at hp

/-- Subterm replacement at a valid position commutes with substitution
(`(t[u]_p)σ = (tσ)[uσ]_p`). -/
theorem replaceAt_subst_of_not_isVar {t s : L.Term V} {p : List ℕ}
    (hp : subtermAt t p = some s) (_hnv : ¬ IsVar s) (u : L.Term V) (σ : V → L.Term W) :
    (replaceAt t p u).subst σ = replaceAt (t.subst σ) p (u.subst σ) := by
  induction p generalizing t with
  | nil =>
    simp
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        simp only [replaceAt, h, ↓reduceDIte, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
        ext j
        by_cases hj : j = ⟨i, h⟩
        · subst hj
          simp [ih hp]
        · simp [Function.update_of_ne hj]
      · simp at hp

/-- Inductive single-hole term contexts over `L` and variable type `V`. -/
inductive Context (L : Language) (V : Type*) where
  /-- The trivial empty context `□`. -/
  | hole : Context L V
  /-- Function symbol `f` with the hole placed inside the `i`-th argument. -/
  | step {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
      (inner : Context L V) : Context L V

/-- Plugs a term `u` into the unique hole of `C : Context L V`. -/
@[expose]
def Context.fill : Context L V → L.Term V → L.Term V
  | .hole, u => u
  | .step f i args inner, u => .func f (Function.update args i (inner.fill u))

@[simp]
theorem Context.fill_hole (u : L.Term V) : (Context.hole : Context L V).fill u = u := by
  rfl

@[simp]
theorem Context.fill_step {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
    (inner : Context L V) (u : L.Term V) :
    (Context.step f i args inner).fill u = .func f (Function.update args i (inner.fill u)) := by
  rfl

/-- Composition of single-hole contexts (`(C₁.comp C₂)[u] = C₁[C₂[u]]`). -/
@[expose]
def Context.comp : Context L V → Context L V → Context L V
  | .hole, C₂ => C₂
  | .step f i args inner, C₂ => .step f i args (inner.comp C₂)

@[simp]
theorem Context.hole_comp (C : Context L V) : Context.hole.comp C = C :=
  rfl

@[simp]
theorem Context.step_comp {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
    (inner C₂ : Context L V) :
    (Context.step f i args inner).comp C₂ = .step f i args (inner.comp C₂) :=
  rfl

@[simp]
theorem Context.fill_comp (C₁ C₂ : Context L V) (u : L.Term V) :
    (C₁.comp C₂).fill u = C₁.fill (C₂.fill u) := by
  induction C₁ with
  | hole => simp [Context.comp]
  | step f i args inner ih => simp [Context.comp, ih]

/-- Applies a substitution `σ` to all side subterms of a context `C`. -/
@[expose]
def Context.subst (σ : V → L.Term W) : Context L V → Context L W
  | .hole => .hole
  | .step f i args inner => .step f i (fun j ↦ (args j).subst σ) (inner.subst σ)

@[simp]
theorem Context.subst_fill (C : Context L V) (u : L.Term V) (σ : V → L.Term W) :
    (C.fill u).subst σ = (C.subst σ).fill (u.subst σ) := by
  induction C with
  | hole => simp [Context.subst]
  | step f i args inner ih =>
    simp only [fill_step, Term.subst, Context.subst, Term.func.injEq, heq_eq_eq, true_and]
    ext j
    by_cases hj : j = i
    · subst hj; simp [ih]
    · simp [Function.update_of_ne hj]

/-- Extracts the single-hole context around position `p` in `t`. -/
@[expose]
def contextAt : L.Term V → List ℕ → Context L V
  | _, [] => .hole
  | .var _, _ :: _ => .hole
  | .func (l := n) f ts, i :: p =>
    if h : i < n then .step f ⟨i, h⟩ ts (contextAt (ts ⟨i, h⟩) p) else .hole

/-- Whenever `p` is a valid position in `t`, filling `contextAt t p` with `u` coincides with
`replaceAt t p u`. -/
theorem contextAt_fill_eq_replaceAt {t s : L.Term V} {p : List ℕ}
    (hp : subtermAt t p = some s) (u : L.Term V) :
    (contextAt t p).fill u = replaceAt t p u := by
  induction p generalizing t with
  | nil => simp [contextAt]
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        simp [contextAt, replaceAt, h, ih hp]
      · simp at hp

/-- Decomposes `t = (contextAt t p)[s]` whenever `subtermAt t p = some s`. -/
theorem contextAt_fill_subterm {t s : L.Term V} {p : List ℕ} (hp : subtermAt t p = some s) :
    (contextAt t p).fill s = t := by
  rw [contextAt_fill_eq_replaceAt hp, replaceAt_subtermAt_self hp]

/-- Tree position of the hole of `C : Context L V`. -/
@[expose]
def Context.holePos : Context L V → List ℕ
  | .hole => []
  | .step _ i _ inner => (i : ℕ) :: inner.holePos

/-- Looking up `C.holePos` inside `C.fill u` recovers `u`. -/
@[simp]
theorem Context.subtermAt_fill_holePos (C : Context L V) (u : L.Term V) :
    subtermAt (C.fill u) C.holePos = some u := by
  induction C with
  | hole => simp [Context.holePos]
  | step f i args inner ih =>
    simp [Context.holePos, subtermAt_func_cons, i.isLt, ih]

end PositionsAndContexts

/-! ### Substitutions and Robinson's Unification Theorem -/

section Unification

variable {L : Language} {V W : Type*}

/-- Composition of substitutions `(σ ∘ₛ τ) x = (σ x).subst τ`. -/
@[expose]
def substComp (σ : V → L.Term W) {U : Type*} (τ : W → L.Term U) : V → L.Term U :=
  fun x ↦ (σ x).subst τ

@[simp]
theorem subst_substComp (t : L.Term V) (σ : V → L.Term W) {U : Type*} (τ : W → L.Term U) :
    t.subst (substComp σ τ) = (t.subst σ).subst τ :=
  (subst_subst t σ τ).symm

/-- Single-variable substitution mapping `x` to `u` and every `y ≠ x` to `Term.var y`. -/
@[expose]
def singleSubst [DecidableEq V] (x : V) (u : L.Term V) : V → L.Term V :=
  Function.update Term.var x u

@[simp]
theorem singleSubst_self [DecidableEq V] (x : V) (u : L.Term V) :
    singleSubst x u x = u := by
  simp [singleSubst]

theorem singleSubst_of_ne [DecidableEq V] {x y : V} (h : y ≠ x) (u : L.Term V) :
    singleSubst x u y = .var y := by
  simp [singleSubst, h]

/-- Key reproductive property of `singleSubst`: if `τ x = u.subst τ`, then post-composing
`singleSubst x u` with `τ` recovers `τ` everywhere. -/
theorem substComp_singleSubst_eq [DecidableEq V] {x : V} {u : L.Term V} {τ : V → L.Term W}
    (h : τ x = u.subst τ) : substComp (singleSubst x u) τ = τ := by
  ext z
  by_cases hz : z = x
  · subst hz
    simp [substComp, h]
  · simp [substComp, singleSubst_of_ne hz]

/-- Substitution `σ` is at least as general as `τ` on variable set `S` when `τ` factors through `σ`
on `S`. -/
@[expose]
def MoreGeneralOn (σ : V → L.Term W) {U : Type*} (τ : V → L.Term U) (S : Set V) : Prop :=
  ∃ ρ : W → L.Term U, ∀ x ∈ S, τ x = (σ x).subst ρ

theorem MoreGeneralOn.refl (σ : V → L.Term W) (S : Set V) : MoreGeneralOn σ σ S :=
  ⟨Term.var, fun x _ ↦ (subst_var (σ x)).symm⟩

theorem MoreGeneralOn.trans {U₁ U₂ : Type*} {σ : V → L.Term W} {τ : V → L.Term U₁}
    {θ : V → L.Term U₂} {S : Set V}
    (h₁ : MoreGeneralOn σ τ S) (h₂ : MoreGeneralOn τ θ S) :
    MoreGeneralOn σ θ S := by
  rcases h₁ with ⟨ρ₁, hρ₁⟩
  rcases h₂ with ⟨ρ₂, hρ₂⟩
  refine ⟨substComp ρ₁ ρ₂, fun x hx ↦ ?_⟩
  rw [hρ₂ x hx, hρ₁ x hx, subst_substComp]

/-- `σ` is a unifier of `t₁` and `t₂` if `t₁.subst σ = t₂.subst σ`. -/
@[expose]
def IsUnifier (t₁ t₂ : L.Term V) (σ : V → L.Term W) : Prop :=
  t₁.subst σ = t₂.subst σ

theorem isUnifier_iff {t₁ t₂ : L.Term V} {σ : V → L.Term W} :
    IsUnifier t₁ t₂ σ ↔ t₁.subst σ = t₂.subst σ :=
  Iff.rfl

/-- `μ : V → L.Term V` is a reproductive *most general unifier* of `t₁` and `t₂` when it unifies
them and every unifier `τ : V → L.Term V` factors through `μ` via `τ` itself
(`(μ x).subst τ = τ x`). -/
structure IsMGU (t₁ t₂ : L.Term V) (μ : V → L.Term V) : Prop where
  /-- `μ` unifies `t₁` and `t₂`. -/
  unifies : IsUnifier t₁ t₂ μ
  /-- Every unifier `τ : V → L.Term V` satisfies `(μ x).subst τ = τ x` for all `x`. -/
  reproductive : ∀ (τ : V → L.Term V), IsUnifier t₁ t₂ τ → ∀ x : V, (μ x).subst τ = τ x

/-- Every reproductive MGU is more general on every variable set `S` than any unifier `τ`. -/
theorem IsMGU.moreGeneralOn {t₁ t₂ : L.Term V} {μ : V → L.Term V} (hμ : IsMGU t₁ t₂ μ)
    (τ : V → L.Term V) (hτ : IsUnifier t₁ t₂ τ) (S : Set V) :
    MoreGeneralOn μ τ S :=
  ⟨τ, fun x _ ↦ (hμ.reproductive τ hτ x).symm⟩

/-- Every reproductive MGU is idempotent (`substComp μ μ = μ`). -/
theorem IsMGU.idempotent {t₁ t₂ : L.Term V} {μ : V → L.Term V} (hμ : IsMGU t₁ t₂ μ) :
    substComp μ μ = μ := by
  ext x
  exact hμ.reproductive μ hμ.unifies x

section RobinsonHelpers

/-- Total node size of a list of term equations. -/
private def eqsSize : List (L.Term V × L.Term V) → ℕ
  | [] => 0
  | (s, t) :: rest => termSize s + termSize t + eqsSize rest

/-- Applies substitution `σ` to both sides of each equation in `eqs`. -/
private def substEqs (σ : V → L.Term V) (eqs : List (L.Term V × L.Term V)) :
    List (L.Term V × L.Term V) :=
  eqs.map fun p ↦ (p.1.subst σ, p.2.subst σ)

private theorem eqsSize_ofFn_append_lt {m : ℕ} (f : L.Functions m) (g : L.Functions m)
    (ts us : Fin m → L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqsSize (List.ofFn (fun i ↦ (ts i, us i)) ++ rest) <
      eqsSize ((.func f ts, .func g us) :: rest) := by
  have hsum : eqsSize (List.ofFn (fun i ↦ (ts i, us i)) ++ rest) =
      (∑ i : Fin m, (termSize (ts i) + termSize (us i))) + eqsSize rest := by
    have hsplit : ∀ l : List (L.Term V × L.Term V),
        eqsSize (l ++ rest) = eqsSize l + eqsSize rest := by
      intro l
      induction l with
      | nil => simp [eqsSize]
      | cons p l ih => simp [eqsSize, ih, Nat.add_assoc]
    rw [hsplit]
    have hofFn : ∀ (k : ℕ) (F : Fin k → L.Term V × L.Term V),
        eqsSize (List.ofFn F) = ∑ i : Fin k, (termSize (F i).1 + termSize (F i).2) := by
      intro k F
      induction k with
      | zero => simp [eqsSize]
      | succ k ih =>
        rw [List.ofFn_succ, eqsSize, ih, Fin.sum_univ_succ]
    rw [hofFn]
  rw [hsum]
  simp only [eqsSize, termSize_func, Finset.sum_add_distrib]
  omega

section RobinsonVars

variable [DecidableEq V]

/-- Finite set of variables occurring in a list of term equations. -/
private def eqsVars : List (L.Term V × L.Term V) → Finset V
  | [] => ∅
  | (s, t) :: rest => s.varFinset ∪ t.varFinset ∪ eqsVars rest

private theorem mem_eqsVars_substEqs_subset {x : V} {u : L.Term V} (hx : x ∉ u.varFinset)
    (rest : List (L.Term V × L.Term V)) :
    eqsVars (substEqs (singleSubst x u) rest) ⊆ (u.varFinset ∪ eqsVars rest).erase x := by
  induction rest with
  | nil => simp [substEqs, eqsVars]
  | cons p rest ih =>
    intro z hz
    have hz' : z ∈ (p.1.subst (singleSubst x u)).varFinset ∨
        z ∈ (p.2.subst (singleSubst x u)).varFinset ∨
        z ∈ eqsVars (substEqs (singleSubst x u) rest) := by
      simpa only [substEqs, List.map_cons, eqsVars, Finset.mem_union, or_assoc] using hz
    rw [Finset.mem_erase]
    rcases hz' with hz₁ | hz₂ | hz₃
    · rw [varFinset_subst, Finset.mem_biUnion] at hz₁
      rcases hz₁ with ⟨y, hy, hzy⟩
      by_cases hyx : y = x
      · subst hyx
        simp only [singleSubst_self] at hzy
        exact ⟨fun hzx ↦ hx (hzx ▸ hzy), Finset.mem_union_left _ hzy⟩
      · simp only [singleSubst_of_ne hyx, Term.varFinset, Finset.mem_singleton] at hzy
        subst hzy
        refine ⟨hyx, Finset.mem_union_right _ ?_⟩
        simp [eqsVars, hy]
    · rw [varFinset_subst, Finset.mem_biUnion] at hz₂
      rcases hz₂ with ⟨y, hy, hzy⟩
      by_cases hyx : y = x
      · subst hyx
        simp only [singleSubst_self] at hzy
        exact ⟨fun hzx ↦ hx (hzx ▸ hzy), Finset.mem_union_left _ hzy⟩
      · simp only [singleSubst_of_ne hyx, Term.varFinset, Finset.mem_singleton] at hzy
        subst hzy
        refine ⟨hyx, Finset.mem_union_right _ ?_⟩
        simp [eqsVars, hy]
    · have hih := ih hz₃
      rw [Finset.mem_erase] at hih
      refine ⟨hih.1, ?_⟩
      rcases Finset.mem_union.mp hih.2 with hu | hr
      · exact Finset.mem_union_left _ hu
      · exact Finset.mem_union_right _ (by simp [eqsVars, hr])

private theorem card_eqsVars_substEqs_lt_left {x : V} {u : L.Term V} (hx : x ∉ u.varFinset)
    (rest : List (L.Term V × L.Term V)) :
    (eqsVars (substEqs (singleSubst x u) rest)).card <
      (eqsVars ((.var x, u) :: rest)).card := by
  have hsub : eqsVars (substEqs (singleSubst x u) rest) ⊆
      (eqsVars ((.var x, u) :: rest)).erase x := by
    refine (mem_eqsVars_substEqs_subset hx rest).trans (Finset.erase_subset_erase x ?_)
    intro z hz
    simp only [eqsVars, Term.varFinset] at hz ⊢
    rcases Finset.mem_union.mp hz with hu | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    · exact Finset.mem_union_right _ hr
  have hxmem : x ∈ eqsVars ((.var x, u) :: rest) := by
    simp [eqsVars]
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxmem)

private theorem card_eqsVars_substEqs_lt_right {x : V} {s : L.Term V} (hx : x ∉ s.varFinset)
    (rest : List (L.Term V × L.Term V)) :
    (eqsVars (substEqs (singleSubst x s) rest)).card <
      (eqsVars ((s, .var x) :: rest)).card := by
  have hsub : eqsVars (substEqs (singleSubst x s) rest) ⊆
      (eqsVars ((s, .var x) :: rest)).erase x := by
    refine (mem_eqsVars_substEqs_subset hx rest).trans (Finset.erase_subset_erase x ?_)
    intro z hz
    simp only [eqsVars, Term.varFinset] at hz ⊢
    rcases Finset.mem_union.mp hz with hs | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
    · exact Finset.mem_union_right _ hr
  have hxmem : x ∈ eqsVars ((s, .var x) :: rest) := by
    simp [eqsVars]
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxmem)

private theorem eqsVars_ofFn_append_subset {m : ℕ} (f : L.Functions m) (g : L.Functions m)
    (ts us : Fin m → L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqsVars (List.ofFn (fun i ↦ (ts i, us i)) ++ rest) ⊆
      eqsVars ((.func f ts, .func g us) :: rest) := by
  have haux : ∀ l : List (L.Term V × L.Term V),
      eqsVars (l ++ rest) = (l.foldr (fun p acc ↦ p.1.varFinset ∪ p.2.varFinset ∪ acc) ∅) ∪
        eqsVars rest := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => simp [eqsVars, ih, Finset.union_assoc]
  rw [haux]
  intro z hz
  rcases Finset.mem_union.mp hz with hl | hr
  · have hmem : ∃ p ∈ List.ofFn (fun i ↦ (ts i, us i)),
        z ∈ p.1.varFinset ∪ p.2.varFinset := by
      generalize List.ofFn (fun i ↦ (ts i, us i)) = l at hl
      induction l with
      | nil => simp at hl
      | cons p l ih =>
        simp only [List.foldr_cons, Finset.mem_union] at hl
        rcases hl with (hp₁ | hp₂) | hl'
        · exact ⟨p, List.mem_cons_self, Finset.mem_union_left _ hp₁⟩
        · exact ⟨p, List.mem_cons_self, Finset.mem_union_right _ hp₂⟩
        · rcases ih hl' with ⟨q, hq, hzq⟩
          exact ⟨q, List.mem_cons_of_mem p hq, hzq⟩
    rcases hmem with ⟨p, hp, hzp⟩
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    simp only [eqsVars, Term.varFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hzp ⊢
    rcases hzp with h1 | h2
    · exact Or.inl (Or.inl ⟨i, h1⟩)
    · exact Or.inl (Or.inr ⟨i, h2⟩)
  · simp [eqsVars, hr]

end RobinsonVars

end RobinsonHelpers

section Robinson

variable [DecidableEq V] [∀ n, DecidableEq (L.Functions n)]

/-- Terminating Robinson / Martelli–Montanari unification of a finite list of term equations. -/
def unifyEqs : List (L.Term V × L.Term V) → Option (V → L.Term V)
  | [] => some Term.var
  | (.var x, .var y) :: rest =>
    if _ : x = y then
      unifyEqs rest
    else
      (unifyEqs (substEqs (singleSubst x (.var y)) rest)).map
        (substComp (singleSubst x (.var y)))
  | (.var x, .func g us) :: rest =>
    if _ : x ∈ (Term.func g us).varFinset then
      none
    else
      (unifyEqs (substEqs (singleSubst x (.func g us)) rest)).map
        (substComp (singleSubst x (.func g us)))
  | (.func f ts, .var x) :: rest =>
    if _ : x ∈ (Term.func f ts).varFinset then
      none
    else
      (unifyEqs (substEqs (singleSubst x (.func f ts)) rest)).map
        (substComp (singleSubst x (.func f ts)))
  | (@Term.func _ _ m f ts, @Term.func _ _ n g us) :: rest =>
    if hmn : m = n then
      if _ : f = hmn ▸ g then
        unifyEqs (List.ofFn (fun i : Fin m ↦ (ts i, us (Fin.cast hmn i))) ++ rest)
      else
        none
    else
      none
termination_by eqs => ((eqsVars eqs).card, eqsSize eqs)
decreasing_by
  · have hsub : (eqsVars rest).card ≤ (eqsVars ((.var x, .var y) :: rest)).card :=
      Finset.card_le_card fun _ hz ↦ Finset.mem_union_right _ hz
    have hsz : eqsSize rest < eqsSize ((.var x, .var y) :: rest) := by
      simp only [eqsSize, termSize_var]; omega
    rcases lt_or_eq_of_le hsub with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ hsz
  · next hxy =>
    exact Prod.Lex.left _ _ (card_eqsVars_substEqs_lt_left (by simp [hxy]) rest)
  · next hx =>
    exact Prod.Lex.left _ _ (card_eqsVars_substEqs_lt_left hx rest)
  · next hx =>
    exact Prod.Lex.left _ _ (card_eqsVars_substEqs_lt_right hx rest)
  · subst hmn
    simp only [Fin.cast_refl, id_eq]
    have hsub : (eqsVars (List.ofFn (fun i : Fin m ↦ (ts i, us i)) ++ rest)).card ≤
        (eqsVars ((.func f ts, .func g us) :: rest)).card :=
      Finset.card_le_card (eqsVars_ofFn_append_subset f g ts us rest)
    have hsz : eqsSize (List.ofFn (fun i : Fin m ↦ (ts i, us i)) ++ rest) <
        eqsSize ((.func f ts, .func g us) :: rest) :=
      eqsSize_ofFn_append_lt f g ts us rest
    rcases lt_or_eq_of_le hsub with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ hsz

/-- Soundness of `unifyEqs`: when `unifyEqs eqs = some μ`, `μ` unifies every equation in `eqs`. -/
theorem unifyEqs_sound {eqs : List (L.Term V × L.Term V)} {μ : V → L.Term V}
    (h : unifyEqs eqs = some μ) : ∀ p ∈ eqs, p.1.subst μ = p.2.subst μ := by
  induction eqs using unifyEqs.induct generalizing μ with
  | case1 =>
    intro p hp
    cases hp
  | case2 =>
    rename_i x rest ih
    rw [unifyEqs] at h
    simp only [↓reduceDIte] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact ih h p hp'
  | case3 =>
    rename_i x y rest hxy ih
    rw [unifyEqs] at h
    simp only [hxy, ↓reduceDIte, Option.map_eq_some_iff] at h
    rcases h with ⟨μ', hμ', rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [substComp, singleSubst_of_ne (Ne.symm hxy)]
    · have hmem : (p.1.subst (singleSubst x (.var y)),
          p.2.subst (singleSubst x (.var y))) ∈ substEqs (singleSubst x (.var y)) rest :=
        List.mem_map_of_mem hp'
      simpa only [subst_substComp] using ih hμ' _ hmem
  | case4 =>
    rename_i x n g us rest hx
    rw [unifyEqs] at h
    split at h
    · cases h
    · next hnot => exact (hnot hx).elim
  | case5 =>
    rename_i x n g us rest hx ih
    rw [unifyEqs] at h
    simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at h
    rcases h with ⟨μ', hμ', rfl⟩
    have hxself : (Term.func g us).subst (singleSubst x (.func g us)) = .func g us := by
      have hcongr : (Term.func g us).subst (singleSubst x (.func g us)) =
          (Term.func g us).subst Term.var :=
        subst_congr_varFinset fun z hz ↦
          singleSubst_of_ne (fun hzx : z = x ↦ hx (hzx ▸ hz)) _
      exact hcongr.trans (subst_var _)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only
      rw [subst_substComp, subst_substComp, Term.subst, singleSubst_self, hxself]
    · have hmem : (p.1.subst (singleSubst x (.func g us)),
          p.2.subst (singleSubst x (.func g us))) ∈
          substEqs (singleSubst x (.func g us)) rest :=
        List.mem_map_of_mem hp'
      simpa only [subst_substComp] using ih hμ' _ hmem
  | case6 =>
    rename_i m f ts x rest hx
    rw [unifyEqs] at h
    split at h
    · cases h
    · next hnot => exact (hnot hx).elim
  | case7 =>
    rename_i m f ts x rest hx ih
    rw [unifyEqs] at h
    simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at h
    rcases h with ⟨μ', hμ', rfl⟩
    have hxself : (Term.func f ts).subst (singleSubst x (.func f ts)) = .func f ts := by
      have hcongr : (Term.func f ts).subst (singleSubst x (.func f ts)) =
          (Term.func f ts).subst Term.var :=
        subst_congr_varFinset fun z hz ↦
          singleSubst_of_ne (fun hzx : z = x ↦ hx (hzx ▸ hz)) _
      exact hcongr.trans (subst_var _)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only
      rw [subst_substComp, subst_substComp, hxself, Term.subst, singleSubst_self]
    · have hmem : (p.1.subst (singleSubst x (.func f ts)),
          p.2.subst (singleSubst x (.func f ts))) ∈
          substEqs (singleSubst x (.func f ts)) rest :=
        List.mem_map_of_mem hp'
      simpa only [subst_substComp] using ih hμ' _ hmem
  | case8 =>
    rename_i m f ts rest us ih
    rw [unifyEqs] at h
    simp only [↓reduceDIte, Fin.cast_refl, id_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
      ext i
      exact ih h (us i, ts i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · exact ih h p (List.mem_append_right _ hp')
  | case9 =>
    rename_i m f ts rest g us hfg
    rw [unifyEqs] at h
    simp [hfg] at h
  | case10 =>
    rename_i m f ts n g us rest hmn
    rw [unifyEqs] at h
    simp [hmn] at h

/-- Reproductive optimality of `unifyEqs`: every unifier `τ : V → L.Term W` of `eqs` satisfies
`(μ x).subst τ = τ x`. -/
theorem unifyEqs_reproductive {eqs : List (L.Term V × L.Term V)} {μ : V → L.Term V}
    (h : unifyEqs eqs = some μ) (τ : V → L.Term W)
    (hτ : ∀ p ∈ eqs, p.1.subst τ = p.2.subst τ) (x : V) :
    (μ x).subst τ = τ x := by
  induction eqs using unifyEqs.induct generalizing x μ with
  | case1 =>
    rw [unifyEqs] at h
    simp only [Option.some.injEq] at h
    subst h
    rfl
  | case2 =>
    rename_i y rest ih
    rw [unifyEqs] at h
    simp only [↓reduceDIte] at h
    exact ih h (fun p hp ↦ hτ p (List.mem_cons_of_mem _ hp)) x
  | case3 =>
    rename_i v₁ v₂ rest hv ih
    rw [unifyEqs] at h
    simp only [hv, ↓reduceDIte, Option.map_eq_some_iff] at h
    rcases h with ⟨μ', hμ', rfl⟩
    have hvτ : τ v₁ = (Term.var v₂ : L.Term V).subst τ :=
      hτ (.var v₁, .var v₂) List.mem_cons_self
    have hcomp := substComp_singleSubst_eq hvτ
    have hrest : ∀ q ∈ substEqs (singleSubst v₁ (.var v₂)) rest, q.1.subst τ = q.2.subst τ := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp', rfl⟩
      rw [← subst_substComp, ← subst_substComp, hcomp]
      exact hτ p (List.mem_cons_of_mem _ hp')
    calc
      ((substComp (singleSubst v₁ (.var v₂)) μ') x).subst τ
          = (singleSubst v₁ (.var v₂) x).subst (fun w ↦ (μ' w).subst τ) := subst_subst _ _ _
      _ = (singleSubst v₁ (.var v₂) x).subst τ := by
        congr 1; ext w; exact ih hμ' hrest w
      _ = τ x := congrFun hcomp x
  | case4 =>
    rename_i v n g us rest hx
    rw [unifyEqs] at h
    split at h
    · cases h
    · next hnot => exact (hnot hx).elim
  | case5 =>
    rename_i v n g us rest hx ih
    rw [unifyEqs] at h
    simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at h
    rcases h with ⟨μ', hμ', rfl⟩
    have hvτ : τ v = (Term.func g us).subst τ :=
      hτ (.var v, .func g us) List.mem_cons_self
    have hcomp := substComp_singleSubst_eq hvτ
    have hrest : ∀ q ∈ substEqs (singleSubst v (.func g us)) rest, q.1.subst τ = q.2.subst τ := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp', rfl⟩
      rw [← subst_substComp, ← subst_substComp, hcomp]
      exact hτ p (List.mem_cons_of_mem _ hp')
    calc
      ((substComp (singleSubst v (.func g us)) μ') x).subst τ
          = (singleSubst v (.func g us) x).subst (fun w ↦ (μ' w).subst τ) := subst_subst _ _ _
      _ = (singleSubst v (.func g us) x).subst τ := by
        congr 1; ext w; exact ih hμ' hrest w
      _ = τ x := congrFun hcomp x
  | case6 =>
    rename_i m f ts v rest hx
    rw [unifyEqs] at h
    split at h
    · cases h
    · next hnot => exact (hnot hx).elim
  | case7 =>
    rename_i m f ts v rest hx ih
    rw [unifyEqs] at h
    simp only [hx, ↓reduceDIte, Option.map_eq_some_iff] at h
    rcases h with ⟨μ', hμ', rfl⟩
    have hvτ : τ v = (Term.func f ts).subst τ :=
      (hτ (.func f ts, .var v) List.mem_cons_self).symm
    have hcomp := substComp_singleSubst_eq hvτ
    have hrest : ∀ q ∈ substEqs (singleSubst v (.func f ts)) rest, q.1.subst τ = q.2.subst τ := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp', rfl⟩
      rw [← subst_substComp, ← subst_substComp, hcomp]
      exact hτ p (List.mem_cons_of_mem _ hp')
    calc
      ((substComp (singleSubst v (.func f ts)) μ') x).subst τ
          = (singleSubst v (.func f ts) x).subst (fun w ↦ (μ' w).subst τ) := subst_subst _ _ _
      _ = (singleSubst v (.func f ts) x).subst τ := by
        congr 1; ext w; exact ih hμ' hrest w
      _ = τ x := congrFun hcomp x
  | case8 =>
    rename_i m f ts rest us ih
    rw [unifyEqs] at h
    simp only [↓reduceDIte, Fin.cast_refl, id_eq] at h
    refine ih h (fun q hq ↦ ?_) x
    rcases List.mem_append.mp hq with hfn | hrest
    · rcases List.mem_ofFn.mp hfn with ⟨i, rfl⟩
      have hhead := hτ (.func f us, .func f ts) List.mem_cons_self
      simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hhead
      exact congrFun hhead i
    · exact hτ q (List.mem_cons_of_mem _ hrest)
  | case9 =>
    rename_i m f ts rest g us hfg
    rw [unifyEqs] at h
    simp [hfg] at h
  | case10 =>
    rename_i m f ts n g us rest hmn
    rw [unifyEqs] at h
    simp [hmn] at h

/-- Failure completeness of `unifyEqs`: when `unifyEqs eqs = none`, no unifier into any variable
type `W` exists. -/
theorem unifyEqs_eq_none {eqs : List (L.Term V × L.Term V)} (h : unifyEqs eqs = none)
    (τ : V → L.Term W) : ¬ (∀ p ∈ eqs, p.1.subst τ = p.2.subst τ) := by
  induction eqs using unifyEqs.induct with
  | case1 => rw [unifyEqs] at h; simp at h
  | case2 =>
    rename_i y rest ih
    rw [unifyEqs] at h
    simp only [↓reduceDIte] at h
    intro hτ
    exact ih h fun p hp ↦ hτ p (List.mem_cons_of_mem _ hp)
  | case3 =>
    rename_i v₁ v₂ rest hv ih
    rw [unifyEqs] at h
    simp only [hv, ↓reduceDIte, Option.map_eq_none_iff] at h
    intro hτ
    have hvτ : τ v₁ = (Term.var v₂ : L.Term V).subst τ :=
      hτ (.var v₁, .var v₂) List.mem_cons_self
    have hcomp := substComp_singleSubst_eq hvτ
    refine ih h fun q hq ↦ ?_
    rcases List.mem_map.mp hq with ⟨p, hp', rfl⟩
    rw [← subst_substComp, ← subst_substComp, hcomp]
    exact hτ p (List.mem_cons_of_mem _ hp')
  | case4 =>
    rename_i v n g us rest hx
    intro hτ
    exact not_unifiable_of_mem_varFinset (not_isVar_func g us) hx τ
      (hτ (.var v, .func g us) List.mem_cons_self)
  | case5 =>
    rename_i v n g us rest hx ih
    rw [unifyEqs] at h
    simp only [hx, ↓reduceDIte, Option.map_eq_none_iff] at h
    intro hτ
    have hvτ : τ v = (Term.func g us).subst τ :=
      hτ (.var v, .func g us) List.mem_cons_self
    have hcomp := substComp_singleSubst_eq hvτ
    refine ih h fun q hq ↦ ?_
    rcases List.mem_map.mp hq with ⟨p, hp', rfl⟩
    rw [← subst_substComp, ← subst_substComp, hcomp]
    exact hτ p (List.mem_cons_of_mem _ hp')
  | case6 =>
    rename_i m f ts v rest hx
    intro hτ
    exact not_unifiable_of_mem_varFinset (not_isVar_func f ts) hx τ
      (hτ (.func f ts, .var v) List.mem_cons_self).symm
  | case7 =>
    rename_i m f ts v rest hx ih
    rw [unifyEqs] at h
    simp only [hx, ↓reduceDIte, Option.map_eq_none_iff] at h
    intro hτ
    have hvτ : τ v = (Term.func f ts).subst τ :=
      (hτ (.func f ts, .var v) List.mem_cons_self).symm
    have hcomp := substComp_singleSubst_eq hvτ
    refine ih h fun q hq ↦ ?_
    rcases List.mem_map.mp hq with ⟨p, hp', rfl⟩
    rw [← subst_substComp, ← subst_substComp, hcomp]
    exact hτ p (List.mem_cons_of_mem _ hp')
  | case8 =>
    rename_i m f ts rest us ih
    rw [unifyEqs] at h
    simp only [↓reduceDIte, Fin.cast_refl, id_eq] at h
    intro hτ
    refine ih h fun q hq ↦ ?_
    rcases List.mem_append.mp hq with hfn | hrest
    · rcases List.mem_ofFn.mp hfn with ⟨i, rfl⟩
      have hhead := hτ (.func f us, .func f ts) List.mem_cons_self
      simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hhead
      exact congrFun hhead i
    · exact hτ q (List.mem_cons_of_mem _ hrest)
  | case9 =>
    rename_i m f ts rest g us hfg
    intro hτ
    have hhead := hτ (.func g us, .func f ts) List.mem_cons_self
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hhead
    exact hfg hhead.1
  | case10 =>
    rename_i m f ts n g us rest hmn
    intro hτ
    have hhead := hτ (.func f ts, .func g us) List.mem_cons_self
    simp only [Term.subst, Term.func.injEq] at hhead
    exact hmn hhead.1

/-- Computable most general unifier of two first-order terms `t₁, t₂ : L.Term V`. -/
def mgu (t₁ t₂ : L.Term V) : Option (V → L.Term V) :=
  unifyEqs [(t₁, t₂)]

/-- Universe-polymorphic reproductive property of `mgu t₁ t₂ = some μ` for unifiers into `W`. -/
theorem mgu_reproductive {t₁ t₂ : L.Term V} {μ : V → L.Term V} (h : mgu t₁ t₂ = some μ)
    (τ : V → L.Term W) (hτ : IsUnifier t₁ t₂ τ) (x : V) :
    (μ x).subst τ = τ x := by
  refine unifyEqs_reproductive h τ (fun p hp ↦ ?_) x
  rcases List.mem_singleton.mp hp with rfl
  exact hτ

/-- Whenever `mgu t₁ t₂ = some μ`, `μ` is a reproductive MGU of `t₁` and `t₂`. -/
theorem mgu_isMGU_of_eq_some {t₁ t₂ : L.Term V} {μ : V → L.Term V} (h : mgu t₁ t₂ = some μ) :
    IsMGU t₁ t₂ μ :=
  ⟨unifyEqs_sound h (t₁, t₂) List.mem_cons_self, fun τ hτ x ↦ mgu_reproductive h τ hτ x⟩

/-- Whenever `mgu t₁ t₂ = none`, no substitution into any variable type `W` can unify `t₁` and
`t₂`. -/
theorem not_isUnifier_of_mgu_eq_none {t₁ t₂ : L.Term V} (h : mgu t₁ t₂ = none)
    (τ : V → L.Term W) : ¬ IsUnifier t₁ t₂ τ := by
  intro hτ
  refine unifyEqs_eq_none h τ fun p hp ↦ ?_
  rcases List.mem_singleton.mp hp with rfl
  exact hτ

/-- **Robinson's Unification Theorem**: two terms `t₁, t₂ : L.Term V` are unifiable (into any
variable type `W`) if and only if `mgu t₁ t₂` returns `some μ`, in which case `μ` is a reproductive
most general unifier. -/
theorem exists_mgu_of_isUnifier {t₁ t₂ : L.Term V} {τ : V → L.Term W} (hτ : IsUnifier t₁ t₂ τ) :
    ∃ μ : V → L.Term V, mgu t₁ t₂ = some μ ∧ IsMGU t₁ t₂ μ := by
  cases hm : mgu t₁ t₂ with
  | some μ => exact ⟨μ, rfl, mgu_isMGU_of_eq_some hm⟩
  | none => exact (not_isUnifier_of_mgu_eq_none hm τ hτ).elim

/-- Idempotence of the computed MGU `mgu t₁ t₂ = some μ`. -/
theorem mgu_idempotent_of_eq_some {t₁ t₂ : L.Term V} {μ : V → L.Term V}
    (h : mgu t₁ t₂ = some μ) : substComp μ μ = μ :=
  (mgu_isMGU_of_eq_some h).idempotent

end Robinson

end Unification

-- Non-vacuity witness: unifying `f(x, g(x))` and `f(g(y), z)` over a non-trivial signature
example :
    let L : Language := { Functions := fun n ↦ Fin (n + 1), Relations := fun _ ↦ Empty }
    ∃ (t₁ t₂ : L.Term (Fin 3)) (μ : Fin 3 → L.Term (Fin 3)),
      ¬ IsVar t₁ ∧ ¬ IsVar t₂ ∧ t₁ ≠ t₂ ∧ mgu t₁ t₂ = some μ ∧ IsMGU t₁ t₂ μ := by
  intro L
  let g : L.Functions 1 := 0
  let f : L.Functions 2 := 1
  let unary (u : L.Term (Fin 3)) : Fin 1 → L.Term (Fin 3) := fun _ ↦ u
  let binary (u₁ u₂ : L.Term (Fin 3)) : Fin 2 → L.Term (Fin 3) :=
    Fin.cases u₁ (fun _ ↦ u₂)
  let t₁ : L.Term (Fin 3) := .func f (binary (.var 0) (.func g (unary (.var 0))))
  let t₂ : L.Term (Fin 3) := .func f (binary (.func g (unary (.var 1))) (.var 2))
  let τ : Fin 3 → L.Term (Fin 3) := fun i ↦
    match i with
    | ⟨0, _⟩ => .func g (unary (.var 1))
    | ⟨1, _⟩ => .var 1
    | ⟨2, _⟩ => .func g (unary (.func g (unary (.var 1))))
  have hτ : IsUnifier t₁ t₂ τ := by
    rw [isUnifier_iff]
    simp only [t₁, t₂, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    ext i
    rcases i with ⟨_ | _ | n, hi⟩
    · rfl
    · rfl
    · omega
  rcases exists_mgu_of_isUnifier hτ with ⟨μ, hmgu, hismgu⟩
  refine ⟨t₁, t₂, μ, not_isVar_func _ _, not_isVar_func _ _, ?_, hmgu, hismgu⟩
  intro heq
  have hsub : subtermAt t₁ [0] = subtermAt t₂ [0] := congrArg (subtermAt · [0]) heq
  simp [t₁, t₂, binary, subtermAt_func_cons] at hsub

end TermRewriting

end PaperLib
