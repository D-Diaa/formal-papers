/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Basic

/-!
# Untyped Call-by-Value Lambda Calculus with Local Higher-Order Store ($\lambda_\rho$)

This module formalizes the syntax, finite higher-order stores, free variables, free locations,
capture-avoiding value substitution, call-by-value evaluation contexts, general contexts,
small-step operational semantics, determinism, well-scopedness, and contextual equivalence for
the $\lambda_\rho$-calculus (untyped call-by-value $\lambda$-calculus with local ground-free
higher-order store of values). All results are proved using only standard Lean axioms.

## Main definitions

- `PaperLib.LambdaCalculus.LambdaRho.Val`, `Term`, `Store`: values, terms, and finite stores.
- `PaperLib.LambdaCalculus.LambdaRho.Store.dom`, `Store.lookup`, `Store.update`, `Store.append`:
  finite partial-map operations on stores.
- `PaperLib.LambdaCalculus.LambdaRho.Val.fv`, `Term.fv`, `Store.fv`, `Val.locs`, `Term.locs`,
  `Store.valLocs`, `Val.subst`, `Term.subst`, `Store.subst`: free variables, free locations,
  and capture-avoiding value substitution.
- `PaperLib.LambdaCalculus.LambdaRho.EvalCtx`, `Ctx`: call-by-value evaluation contexts and general
  single-hole contexts with plugging, locations, bound variables, and composition.
- `PaperLib.LambdaCalculus.LambdaRho.Step`, `Steps`, `IsNormalForm`, `Terminates`, `WellScoped`,
  `CtxEquiv`: operational semantics, well-scopedness, and contextual equivalence.

## Main results

- `PaperLib.LambdaCalculus.LambdaRho.Store.mem_dom_iff_exists_lookup`,
  `Store.lookup_update_self`, `Store.lookup_update_ne`, `Store.dom_update`, `Store.dom_append`,
  `Store.dom_subst`: partial-map and domain laws for finite stores.
- `PaperLib.LambdaCalculus.LambdaRho.Ctx.plug_comp`, `Ctx.boundVars_comp`: composition laws for
  general contexts.
- `PaperLib.LambdaCalculus.LambdaRho.Step.deterministic`, `isNormalForm_val`, `terminates_val`,
  `not_terminates_of_step_self`, `terminates_iff_of_step`: determinism and termination results.
- `PaperLib.LambdaCalculus.LambdaRho.CtxEquiv.equivalence`, `CtxEquiv.mono`, `CtxEquiv.congr`:
  equivalence, monotonicity, and congruence of contextual equivalence.
- `PaperLib.LambdaCalculus.LambdaRho.terminates_storeExample`, `not_terminates_omegaTerm`,
  `not_ctxEquiv_idVal_omegaTerm`, `not_ctxEquiv_assign_store`: canonical stateful evaluation
  and contextual-equivalence separation witnesses.

## References

- Jan Schwinghammer, Lars Birkedal, Bernhard Reus, and Hongseok Yang, *Nested Hoare Triples and
  Frame Rules for Higher-order Store*, Logical Methods in Computer Science 7(3:21), 2011,
  `doi:10.2168/lmcs-7(3:21)2011`, `arXiv:1109.3031`.
- Davide Sangiorgi, Naoki Kobayashi, and Eijiro Sumii, *Logical Bisimulations and Functional
  Languages*, FSEN 2007, Lecture Notes in Computer Science 4767, Springer, 2007,
  `doi:10.1007/978-3-540-75698-9_24`.
- Gordon D. Plotkin, *Call-by-name, call-by-value and the $\lambda$-calculus*, Theoretical
  Computer Science 1(2), 1975, pp. 125–159, `doi:10.1016/0304-3975(75)90017-1`.
-/

namespace PaperLib.LambdaCalculus.LambdaRho

public section

universe u v

variable {Var : Type u} {Loc : Type v}

/-! ### Syntax: Values, Terms, and Finite Higher-Order Stores -/

mutual
  /-- Values of the $\lambda_\rho$-calculus: variables and $\lambda$-abstractions.
  Locations are excluded from values. -/
  inductive Val (Var : Type u) (Loc : Type v) : Type (max u v)
    | var (x : Var)
    | lam (x : Var) (body : Term Var Loc)

  /-- Terms of the $\lambda_\rho$-calculus: values, applications, local store allocation
  $\rho S. M$, store assignment $\ell := V; M$, and dereferencing $!\ell$. -/
  inductive Term (Var : Type u) (Loc : Type v) : Type (max u v)
    | val (V : Val Var Loc)
    | app (fn arg : Term Var Loc)
    | alloc (S : Store Var Loc) (body : Term Var Loc)
    | assign (l : Loc) (V : Val Var Loc) (body : Term Var Loc)
    | deref (l : Loc)

  /-- Finite higher-order stores mapping locations to values. -/
  inductive Store (Var : Type u) (Loc : Type v) : Type (max u v)
    | empty
    | cons (l : Loc) (V : Val Var Loc) (rest : Store Var Loc)
end

/-! ### Finite Partial-Map Operations on Stores -/

section StoreOps

variable [DecidableEq Loc] (V W : Val Var Loc) (S : Store Var Loc)

/-- The finite domain of a store (the set of bound locations). -/
def Store.dom : Store Var Loc → Finset Loc
  | .empty => ∅
  | .cons l _ rest => insert l rest.dom

/-- Domain of the empty store. -/
@[simp] theorem Store.dom_empty : (Store.empty : Store Var Loc).dom = ∅ := by rfl

/-- Domain of a cons-store. -/
@[simp] theorem Store.dom_cons (l : Loc) : (Store.cons l V S).dom = insert l S.dom := by rfl

/-- Look up the value stored at location `l` (returning the first binding). -/
def Store.lookup : Store Var Loc → Loc → Option (Val Var Loc)
  | .empty, _ => none
  | .cons l' V rest, l => if l = l' then some V else rest.lookup l

/-- Lookup in the empty store. -/
@[simp] theorem Store.lookup_empty (l : Loc) :
    (Store.empty : Store Var Loc).lookup l = none := by rfl

/-- Lookup in a cons-store. -/
@[simp] theorem Store.lookup_cons (l' l : Loc) :
    (Store.cons l' V S).lookup l = if l = l' then some V else S.lookup l := by rfl

/-- A location belongs to the domain of a store iff lookup succeeds. -/
theorem Store.mem_dom_iff_exists_lookup :
    ∀ (S : Store Var Loc) (l : Loc), l ∈ S.dom ↔ ∃ V : Val Var Loc, S.lookup l = some V
  | .empty, _ => by simp
  | .cons l' _ rest, l => by
    by_cases h : l = l'
    · subst h; simp
    · simp [h, Store.mem_dom_iff_exists_lookup rest l]

/-- Update location `l` to value `V` in store `S`, replacing the binding in place if present
or extending the store if absent. -/
def Store.update : Store Var Loc → Loc → Val Var Loc → Store Var Loc
  | .empty, l, V => .cons l V .empty
  | .cons l' W rest, l, V => if l = l' then .cons l V rest else .cons l' W (rest.update l V)

/-- Updating the empty store creates a singleton store. -/
@[simp] theorem Store.update_empty (l : Loc) :
    (Store.empty : Store Var Loc).update l V = .cons l V .empty := by rfl

/-- Updating a cons-store replaces the head binding if keys match and recurses otherwise. -/
@[simp] theorem Store.update_cons (l' l : Loc) :
    (Store.cons l' W S).update l V =
      if l = l' then .cons l V S else .cons l' W (S.update l V) := by rfl

/-- Looking up an updated location returns the newly stored value. -/
@[simp] theorem Store.lookup_update_self :
    ∀ (S : Store Var Loc) (l : Loc) (V : Val Var Loc), (S.update l V).lookup l = some V
  | .empty, _, _ => by simp
  | .cons l' _ rest, l, V => by
    by_cases h : l = l'
    · subst h; simp
    · simp [h, Store.lookup_update_self rest l V]

/-- Looking up a distinct location is unaffected by updating `l`. -/
@[simp] theorem Store.lookup_update_ne :
    ∀ (S : Store Var Loc) {l l' : Loc} (V : Val Var Loc),
      l' ≠ l → (S.update l V).lookup l' = S.lookup l'
  | .empty, _, _, _, h => by simp [h]
  | .cons l₀ _ rest, l, l', V, h => by
    by_cases h₀ : l = l₀
    · subst h₀; simp [h]
    · by_cases h₁ : l' = l₀
      · subst h₁; simp [h₀]
      · simp [h₀, h₁, Store.lookup_update_ne rest V h]

/-- Updating location `l` inserts `l` into the domain. -/
@[simp] theorem Store.dom_update :
    ∀ (S : Store Var Loc) (l : Loc) (V : Val Var Loc), (S.update l V).dom = insert l S.dom
  | .empty, _, _ => by simp
  | .cons l' _ rest, l, V => by
    by_cases h : l = l'
    · subst h; simp
    · simp [h, Store.dom_update rest l V, Finset.insert_comm]

/-- Updating an already allocated location preserves the store domain. -/
theorem Store.dom_update_of_mem {S : Store Var Loc} {l : Loc} (hl : l ∈ S.dom)
    (V : Val Var Loc) : (S.update l V).dom = S.dom := by simp [Finset.insert_eq_of_mem hl]

end StoreOps

/-- Concatenate two stores $S_1 \cdot S_2$. -/
def Store.append : Store Var Loc → Store Var Loc → Store Var Loc
  | .empty, S₂ => S₂
  | .cons l V rest, S₂ => .cons l V (rest.append S₂)

/-- Left identity of store concatenation. -/
@[simp] theorem Store.append_empty_left (S : Store Var Loc) :
    Store.empty.append S = S := by rfl

/-- Store concatenation distributes over `Store.cons`. -/
@[simp] theorem Store.append_cons (l : Loc) (V : Val Var Loc) (rest S₂ : Store Var Loc) :
    (Store.cons l V rest).append S₂ = .cons l V (rest.append S₂) := by rfl

/-- The domain of a concatenated store is the union of the domains. -/
@[simp] theorem Store.dom_append [DecidableEq Loc] :
    ∀ (S₁ S₂ : Store Var Loc), (S₁.append S₂).dom = S₁.dom ∪ S₂.dom
  | .empty, _ => by simp
  | .cons _ _ rest, S₂ => by simp [Store.dom_append rest S₂, Finset.insert_union]

/-! ### Free Variables, Free Locations, and Capture-Avoiding Substitution -/

section FreeVars

variable [DecidableEq Var] (V : Val Var Loc) (M N : Term Var Loc) (S : Store Var Loc)

mutual
  /-- Free variables of a $\lambda_\rho$-value. -/
  def Val.fv : Val Var Loc → Finset Var
    | .var x => {x}
    | .lam x M => M.fv.erase x

  /-- Free variables of a $\lambda_\rho$-term. -/
  def Term.fv : Term Var Loc → Finset Var
    | .val V => V.fv
    | .app M N => M.fv ∪ N.fv
    | .alloc S M => S.fv ∪ M.fv
    | .assign _ V M => V.fv ∪ M.fv
    | .deref _ => ∅

  /-- Free variables occurring in the values of a store. -/
  def Store.fv : Store Var Loc → Finset Var
    | .empty => ∅
    | .cons _ V rest => V.fv ∪ rest.fv
end

/-- Free variables of `Val.var`. -/
@[simp] theorem Val.fv_var (x : Var) : (Val.var x : Val Var Loc).fv = {x} := by rfl

/-- Free variables of `Val.lam`. -/
@[simp] theorem Val.fv_lam (x : Var) : (Val.lam x M).fv = M.fv.erase x := by rfl

/-- Free variables of `Term.val`. -/
@[simp] theorem Term.fv_val : (Term.val V).fv = V.fv := by rfl

/-- Free variables of `Term.app`. -/
@[simp] theorem Term.fv_app : (Term.app M N).fv = M.fv ∪ N.fv := by rfl

/-- Free variables of `Term.alloc`. -/
@[simp] theorem Term.fv_alloc : (Term.alloc S M).fv = S.fv ∪ M.fv := by rfl

/-- Free variables of `Term.assign`. -/
@[simp] theorem Term.fv_assign (l : Loc) : (Term.assign l V M).fv = V.fv ∪ M.fv := by rfl

/-- Free variables of `Term.deref`. -/
@[simp] theorem Term.fv_deref (l : Loc) : (Term.deref l : Term Var Loc).fv = ∅ := by rfl

/-- Free variables of `Store.empty`. -/
@[simp] theorem Store.fv_empty : (Store.empty : Store Var Loc).fv = ∅ := by rfl

/-- Free variables of `Store.cons`. -/
@[simp] theorem Store.fv_cons (l : Loc) : (Store.cons l V S).fv = V.fv ∪ S.fv := by rfl

end FreeVars

section FreeLocs

variable [DecidableEq Loc] (V : Val Var Loc) (M N : Term Var Loc) (S : Store Var Loc)

mutual
  /-- Free locations occurring in a $\lambda_\rho$-value. -/
  def Val.locs : Val Var Loc → Finset Loc
    | .var _ => ∅
    | .lam _ M => M.locs

  /-- Free locations of a $\lambda_\rho$-term ($\mathrm{dom}(S)$ is bound in $\rho S. M$). -/
  def Term.locs : Term Var Loc → Finset Loc
    | .val V => V.locs
    | .app M N => M.locs ∪ N.locs
    | .alloc S M => (S.valLocs ∪ M.locs) \ S.dom
    | .assign l V M => insert l (V.locs ∪ M.locs)
    | .deref l => {l}

  /-- Locations occurring in the values stored in `S` ($\mathrm{supp}_{\mathrm{Loc}}(S)$). -/
  def Store.valLocs : Store Var Loc → Finset Loc
    | .empty => ∅
    | .cons _ V rest => V.locs ∪ rest.valLocs
end

/-- Locations of `Val.var`. -/
@[simp] theorem Val.locs_var (x : Var) : (Val.var x : Val Var Loc).locs = ∅ := by rfl

/-- Locations of `Val.lam`. -/
@[simp] theorem Val.locs_lam (x : Var) : (Val.lam x M).locs = M.locs := by rfl

/-- Locations of `Term.val`. -/
@[simp] theorem Term.locs_val : (Term.val V).locs = V.locs := by rfl

/-- Locations of `Term.app`. -/
@[simp] theorem Term.locs_app : (Term.app M N).locs = M.locs ∪ N.locs := by rfl

/-- Locations of `Term.alloc`. -/
@[simp] theorem Term.locs_alloc : (Term.alloc S M).locs = (S.valLocs ∪ M.locs) \ S.dom := by rfl

/-- Locations of `Term.assign`. -/
@[simp] theorem Term.locs_assign (l : Loc) :
    (Term.assign l V M).locs = insert l (V.locs ∪ M.locs) := by rfl

/-- Locations of `Term.deref`. -/
@[simp] theorem Term.locs_deref (l : Loc) : (Term.deref l : Term Var Loc).locs = {l} := by rfl

/-- Value locations of `Store.empty`. -/
@[simp] theorem Store.valLocs_empty : (Store.empty : Store Var Loc).valLocs = ∅ := by rfl

/-- Value locations of `Store.cons`. -/
@[simp] theorem Store.valLocs_cons (l : Loc) :
    (Store.cons l V S).valLocs = V.locs ∪ S.valLocs := by rfl

end FreeLocs

mutual
  private def Val.size : Val Var Loc → ℕ
    | .var _ => 1
    | .lam _ M => M.size + 1

  private def Term.size : Term Var Loc → ℕ
    | .val V => V.size + 1
    | .app M N => M.size + N.size + 1
    | .alloc S M => S.size + M.size + 1
    | .assign _ V M => V.size + M.size + 1
    | .deref _ => 1

  private def Store.size : Store Var Loc → ℕ
    | .empty => 1
    | .cons _ V rest => V.size + rest.size + 1
end

mutual
  private def Val.perm (π : Equiv.Perm Var) : Val Var Loc → Val Var Loc
    | .var x => .var (π x)
    | .lam x M => .lam (π x) (M.perm π)

  private def Term.perm (π : Equiv.Perm Var) : Term Var Loc → Term Var Loc
    | .val V => .val (V.perm π)
    | .app M N => .app (M.perm π) (N.perm π)
    | .alloc S M => .alloc (S.perm π) (M.perm π)
    | .assign l V M => .assign l (V.perm π) (M.perm π)
    | .deref l => .deref l

  private def Store.perm (π : Equiv.Perm Var) : Store Var Loc → Store Var Loc
    | .empty => .empty
    | .cons l V rest => .cons l (V.perm π) (rest.perm π)
end

mutual
  private theorem Val.size_perm (π : Equiv.Perm Var) :
      ∀ V : Val Var Loc, (V.perm π).size = V.size
    | .var _ => rfl
    | .lam _ M => congrArg (· + 1) (Term.size_perm π M)

  private theorem Term.size_perm (π : Equiv.Perm Var) :
      ∀ M : Term Var Loc, (M.perm π).size = M.size
    | .val V => congrArg (· + 1) (Val.size_perm π V)
    | .app M N => by simp only [Term.perm, Term.size, Term.size_perm π M, Term.size_perm π N]
    | .alloc S M => by simp only [Term.perm, Term.size, Store.size_perm π S, Term.size_perm π M]
    | .assign _ V M => by simp only [Term.perm, Term.size, Val.size_perm π V, Term.size_perm π M]
    | .deref _ => rfl

  private theorem Store.size_perm (π : Equiv.Perm Var) :
      ∀ S : Store Var Loc, (S.perm π).size = S.size
    | .empty => rfl
    | .cons _ V rest => by
      simp only [Store.perm, Store.size, Val.size_perm π V, Store.size_perm π rest]
end

section Subst

variable [DecidableEq Var] [Infinite Var]

mutual
  /-- Capture-avoiding substitution of value `W` for variable `x` inside a value `V`. -/
  noncomputable def Val.subst (V : Val Var Loc) (x : Var) (W : Val Var Loc) : Val Var Loc :=
    match V with
    | .var y => if y = x then W else .var y
    | .lam y body =>
      if y = x then .lam y body
      else if y ∉ W.fv then .lam y (body.subst x W)
      else
        let z := Classical.choose
          (Infinite.exists_notMem_finset ({x, y} ∪ W.fv ∪ body.fv))
        .lam z ((body.perm (Equiv.swap y z)).subst x W)
  termination_by V.size
  decreasing_by all_goals simp_wf; simp [Val.size, Term.size_perm]

  /-- Capture-avoiding substitution of value `W` for variable `x` inside a term `M`. -/
  noncomputable def Term.subst (M : Term Var Loc) (x : Var) (W : Val Var Loc) : Term Var Loc :=
    match M with
    | .val V => .val (V.subst x W)
    | .app M₁ M₂ => .app (M₁.subst x W) (M₂.subst x W)
    | .alloc S M₁ => .alloc (S.subst x W) (M₁.subst x W)
    | .assign l V M₁ => .assign l (V.subst x W) (M₁.subst x W)
    | .deref l => .deref l
  termination_by M.size
  decreasing_by all_goals simp only [Term.size]; omega

  /-- Capture-avoiding substitution of value `W` for variable `x` inside a store `S`. -/
  noncomputable def Store.subst (S : Store Var Loc) (x : Var) (W : Val Var Loc) : Store Var Loc :=
    match S with
    | .empty => .empty
    | .cons l V rest => .cons l (V.subst x W) (rest.subst x W)
  termination_by S.size
  decreasing_by all_goals simp only [Store.size]; omega
end

variable (x : Var) (W V : Val Var Loc) (M N : Term Var Loc) (S : Store Var Loc)

/-- Substitution on a matching variable value. -/
@[simp] theorem Val.subst_var_self : (Val.var x).subst x W = W := by rw [Val.subst]; simp

/-- Substitution on a distinct variable value. -/
@[simp] theorem Val.subst_var_ne {x y : Var} (h : y ≠ x) :
    (Val.var y).subst x W = .var y := by rw [Val.subst]; simp [h]

/-- Substitution under a binder for the same variable. -/
@[simp] theorem Val.subst_lam_self : (Val.lam x M).subst x W = .lam x M := by rw [Val.subst]; simp

/-- Substitution under a non-capturing binder. -/
@[simp] theorem Val.subst_lam_notMem_fv {x y : Var} {W : Val Var Loc} {M : Term Var Loc}
    (hyx : y ≠ x) (hyW : y ∉ W.fv) :
    (Val.lam y M).subst x W = .lam y (M.subst x W) := by rw [Val.subst]; simp [hyx, hyW]

/-- Substitution on `Term.val`. -/
@[simp] theorem Term.subst_val : (Term.val V).subst x W = .val (V.subst x W) := by rw [Term.subst]

/-- Substitution on `Term.app`. -/
@[simp] theorem Term.subst_app :
    (Term.app M N).subst x W = .app (M.subst x W) (N.subst x W) := by rw [Term.subst]

/-- Substitution on `Term.alloc`. -/
@[simp] theorem Term.subst_alloc :
    (Term.alloc S M).subst x W = .alloc (S.subst x W) (M.subst x W) := by rw [Term.subst]

/-- Substitution on `Term.assign`. -/
@[simp] theorem Term.subst_assign (l : Loc) :
    (Term.assign l V M).subst x W = .assign l (V.subst x W) (M.subst x W) := by rw [Term.subst]

/-- Substitution on `Term.deref`. -/
@[simp] theorem Term.subst_deref (l : Loc) : (Term.deref l).subst x W = .deref l := by
  rw [Term.subst]

/-- Substitution on `Store.empty`. -/
@[simp] theorem Store.subst_empty : (Store.empty : Store Var Loc).subst x W = .empty := by
  rw [Store.subst]

/-- Substitution on `Store.cons`. -/
@[simp] theorem Store.subst_cons (l : Loc) :
    (Store.cons l V S).subst x W = .cons l (V.subst x W) (S.subst x W) := by rw [Store.subst]

/-- Value substitution preserves the domain of a store. -/
@[simp] theorem Store.dom_subst [DecidableEq Loc] :
    ∀ S : Store Var Loc, (S.subst x W).dom = S.dom
  | .empty => by simp
  | .cons _ _ rest => by simp [Store.dom_subst rest]

end Subst

/-! ### Evaluation Contexts and General Contexts -/

/-- Left-to-right call-by-value evaluation contexts $E ::= [\cdot] \mid V\,E \mid E\,M$. -/
inductive EvalCtx (Var : Type u) (Loc : Type v) : Type (max u v)
  | hole
  | appR (V : Val Var Loc) (E : EvalCtx Var Loc)
  | appL (E : EvalCtx Var Loc) (M : Term Var Loc)

section EvalCtxOps

variable (V : Val Var Loc) (M N : Term Var Loc) (E : EvalCtx Var Loc)

/-- Plug a term into the hole of an evaluation context. -/
def EvalCtx.plug : EvalCtx Var Loc → Term Var Loc → Term Var Loc
  | .hole, M => M
  | .appR V E, M => .app (.val V) (E.plug M)
  | .appL E N, M => .app (E.plug M) N

/-- Plugging into `EvalCtx.hole`. -/
@[simp] theorem EvalCtx.plug_hole : (EvalCtx.hole : EvalCtx Var Loc).plug M = M := by rfl

/-- Plugging into `EvalCtx.appR`. -/
@[simp] theorem EvalCtx.plug_appR : (EvalCtx.appR V E).plug M = .app (.val V) (E.plug M) := by rfl

/-- Plugging into `EvalCtx.appL`. -/
@[simp] theorem EvalCtx.plug_appL : (EvalCtx.appL E N).plug M = .app (E.plug M) N := by rfl

/-- Free locations occurring in an evaluation context ($\mathrm{supp}_{\mathrm{Loc}}(E)$). -/
def EvalCtx.locs [DecidableEq Loc] : EvalCtx Var Loc → Finset Loc
  | .hole => ∅
  | .appR V E => V.locs ∪ E.locs
  | .appL E M => E.locs ∪ M.locs

/-- Locations of `EvalCtx.hole`. -/
@[simp] theorem EvalCtx.locs_hole [DecidableEq Loc] :
    (EvalCtx.hole : EvalCtx Var Loc).locs = ∅ := by rfl

/-- Locations of `EvalCtx.appR`. -/
@[simp] theorem EvalCtx.locs_appR [DecidableEq Loc] :
    (EvalCtx.appR V E).locs = V.locs ∪ E.locs := by rfl

/-- Locations of `EvalCtx.appL`. -/
@[simp] theorem EvalCtx.locs_appL [DecidableEq Loc] :
    (EvalCtx.appL E M).locs = E.locs ∪ M.locs := by rfl

end EvalCtxOps

/-- General single-hole contexts for the $\lambda_\rho$-calculus, covering every term position. -/
inductive Ctx (Var : Type u) (Loc : Type v) : Type (max u v)
  | hole
  | lam (x : Var) (C : Ctx Var Loc)
  | appL (C : Ctx Var Loc) (N : Term Var Loc)
  | appR (M : Term Var Loc) (C : Ctx Var Loc)
  | allocBody (S : Store Var Loc) (C : Ctx Var Loc)
  | allocVal (S₁ : Store Var Loc) (l : Loc) (x : Var) (C : Ctx Var Loc)
      (S₂ : Store Var Loc) (M : Term Var Loc)
  | assignBody (l : Loc) (V : Val Var Loc) (C : Ctx Var Loc)
  | assignVal (l : Loc) (x : Var) (C : Ctx Var Loc) (M : Term Var Loc)

section CtxOps

variable (x : Var) (l : Loc) (V : Val Var Loc) (M N : Term Var Loc)
  (S S₁ S₂ : Store Var Loc) (C D : Ctx Var Loc)

/-- Plug a term into the hole of a general context (variable- and location-capturing). -/
def Ctx.plug : Ctx Var Loc → Term Var Loc → Term Var Loc
  | .hole, M => M
  | .lam x C, M => .val (.lam x (C.plug M))
  | .appL C N, M => .app (C.plug M) N
  | .appR N C, M => .app N (C.plug M)
  | .allocBody S C, M => .alloc S (C.plug M)
  | .allocVal S₁ l x C S₂ N, M => .alloc (S₁.append (.cons l (.lam x (C.plug M)) S₂)) N
  | .assignBody l V C, M => .assign l V (C.plug M)
  | .assignVal l x C N, M => .assign l (.lam x (C.plug M)) N

/-- Plugging into `Ctx.hole`. -/
@[simp] theorem Ctx.plug_hole : (Ctx.hole : Ctx Var Loc).plug M = M := by rfl

/-- Plugging into `Ctx.lam`. -/
@[simp] theorem Ctx.plug_lam : (Ctx.lam x C).plug M = .val (.lam x (C.plug M)) := by rfl

/-- Plugging into `Ctx.appL`. -/
@[simp] theorem Ctx.plug_appL : (Ctx.appL C N).plug M = .app (C.plug M) N := by rfl

/-- Plugging into `Ctx.appR`. -/
@[simp] theorem Ctx.plug_appR : (Ctx.appR N C).plug M = .app N (C.plug M) := by rfl

/-- Plugging into `Ctx.allocBody`. -/
@[simp] theorem Ctx.plug_allocBody : (Ctx.allocBody S C).plug M = .alloc S (C.plug M) := by rfl

/-- Plugging into `Ctx.allocVal`. -/
@[simp] theorem Ctx.plug_allocVal :
    (Ctx.allocVal S₁ l x C S₂ N).plug M =
      .alloc (S₁.append (.cons l (.lam x (C.plug M)) S₂)) N := by rfl

/-- Plugging into `Ctx.assignBody`. -/
@[simp] theorem Ctx.plug_assignBody : (Ctx.assignBody l V C).plug M = .assign l V (C.plug M) := by
  rfl

/-- Plugging into `Ctx.assignVal`. -/
@[simp] theorem Ctx.plug_assignVal :
    (Ctx.assignVal l x C N).plug M = .assign l (.lam x (C.plug M)) N := by rfl

/-- Variables bound along the path from the root to the hole of a general context. -/
def Ctx.boundVars [DecidableEq Var] : Ctx Var Loc → Finset Var
  | .hole => ∅
  | .lam x C => insert x C.boundVars
  | .appL C _ => C.boundVars
  | .appR _ C => C.boundVars
  | .allocBody _ C => C.boundVars
  | .allocVal _ _ x C _ _ => insert x C.boundVars
  | .assignBody _ _ C => C.boundVars
  | .assignVal _ x C _ => insert x C.boundVars

/-- Bound variables of `Ctx.hole`. -/
@[simp] theorem Ctx.boundVars_hole [DecidableEq Var] :
    (Ctx.hole : Ctx Var Loc).boundVars = ∅ := by rfl

/-- Bound variables of `Ctx.lam`. -/
@[simp] theorem Ctx.boundVars_lam [DecidableEq Var] :
    (Ctx.lam x C).boundVars = insert x C.boundVars := by rfl

/-- Bound variables of `Ctx.appL`. -/
@[simp] theorem Ctx.boundVars_appL [DecidableEq Var] : (Ctx.appL C N).boundVars = C.boundVars := by
  rfl

/-- Bound variables of `Ctx.appR`. -/
@[simp] theorem Ctx.boundVars_appR [DecidableEq Var] : (Ctx.appR M C).boundVars = C.boundVars := by
  rfl

/-- Bound variables of `Ctx.allocBody`. -/
@[simp] theorem Ctx.boundVars_allocBody [DecidableEq Var] :
    (Ctx.allocBody S C).boundVars = C.boundVars := by rfl

/-- Bound variables of `Ctx.allocVal`. -/
@[simp] theorem Ctx.boundVars_allocVal [DecidableEq Var] :
    (Ctx.allocVal S₁ l x C S₂ M).boundVars = insert x C.boundVars := by rfl

/-- Bound variables of `Ctx.assignBody`. -/
@[simp] theorem Ctx.boundVars_assignBody [DecidableEq Var] :
    (Ctx.assignBody l V C).boundVars = C.boundVars := by rfl

/-- Bound variables of `Ctx.assignVal`. -/
@[simp] theorem Ctx.boundVars_assignVal [DecidableEq Var] :
    (Ctx.assignVal l x C M).boundVars = insert x C.boundVars := by rfl

/-- Composition of two general contexts. -/
def Ctx.comp : Ctx Var Loc → Ctx Var Loc → Ctx Var Loc
  | .hole, D => D
  | .lam x C, D => .lam x (C.comp D)
  | .appL C N, D => .appL (C.comp D) N
  | .appR M C, D => .appR M (C.comp D)
  | .allocBody S C, D => .allocBody S (C.comp D)
  | .allocVal S₁ l x C S₂ M, D => .allocVal S₁ l x (C.comp D) S₂ M
  | .assignBody l V C, D => .assignBody l V (C.comp D)
  | .assignVal l x C M, D => .assignVal l x (C.comp D) M

/-- Left identity of general-context composition. -/
@[simp] theorem Ctx.comp_hole : Ctx.hole.comp D = D := by rfl

/-- Plugging into a composed general context equals iterated plugging. -/
@[simp] theorem Ctx.plug_comp : (C.comp D).plug M = C.plug (D.plug M) := by
  induction C with
  | hole => rfl
  | lam _ _ ih | appL _ _ ih | appR _ _ ih | allocBody _ _ ih
  | allocVal _ _ _ _ _ _ ih | assignBody _ _ _ ih | assignVal _ _ _ _ ih => simp [Ctx.comp, ih]

/-- Bound variables of a composed general context are the union of the bound variables. -/
@[simp] theorem Ctx.boundVars_comp [DecidableEq Var] :
    (C.comp D).boundVars = C.boundVars ∪ D.boundVars := by
  induction C with
  | hole => simp
  | lam _ _ ih | allocVal _ _ _ _ _ _ ih | assignVal _ _ _ _ ih =>
    simp [Ctx.comp, ih, Finset.insert_union]
  | appL _ _ ih | appR _ _ ih | allocBody _ _ ih | assignBody _ _ _ ih => simp [Ctx.comp, ih]

end CtxOps

/-! ### Small-Step Operational Semantics and Determinism -/

section Semantics

variable [DecidableEq Var] [DecidableEq Loc] [Infinite Var]

/-- One-step call-by-value operational semantics of the $\lambda_\rho$-calculus on
configurations `(M, S)`. -/
inductive Step : (Term Var Loc × Store Var Loc) → (Term Var Loc × Store Var Loc) → Prop
  | beta (E : EvalCtx Var Loc) (x : Var) (M : Term Var Loc) (V : Val Var Loc)
      (S : Store Var Loc) :
      Step (E.plug (.app (.val (.lam x M)) (.val V)), S) (E.plug (M.subst x V), S)
  | deref (E : EvalCtx Var Loc) (l : Loc) (V : Val Var Loc) (S : Store Var Loc)
      (hl : S.lookup l = some V) :
      Step (E.plug (.deref l), S) (E.plug (.val V), S)
  | assign (E : EvalCtx Var Loc) (l : Loc) (V : Val Var Loc) (M : Term Var Loc)
      (S : Store Var Loc) (hl : l ∈ S.dom) :
      Step (E.plug (.assign l V M), S) (E.plug M, S.update l V)
  | alloc (E : EvalCtx Var Loc) (S' : Store Var Loc) (M : Term Var Loc) (S : Store Var Loc)
      (hdisj : Disjoint S'.dom (S.dom ∪ S.valLocs ∪ E.locs)) :
      Step (E.plug (.alloc S' M), S) (E.plug M, S.append S')

/-- Multi-step operational semantics: reflexive-transitive closure of `Step`. -/
def Steps : (Term Var Loc × Store Var Loc) → (Term Var Loc × Store Var Loc) → Prop :=
  Relation.ReflTransGen Step

/-- Unfolding equation for `Steps`. -/
theorem steps_def (c₁ c₂ : Term Var Loc × Store Var Loc) :
    Steps c₁ c₂ ↔ Relation.ReflTransGen Step c₁ c₂ := by exact Iff.rfl

/-- Reflexivity of `Steps`. -/
theorem Steps.refl (c : Term Var Loc × Store Var Loc) : Steps c c := Relation.ReflTransGen.refl

/-- Single-step inclusion into `Steps`. -/
theorem Steps.single {c₁ c₂ : Term Var Loc × Store Var Loc} (h : Step c₁ c₂) : Steps c₁ c₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of `Steps`. -/
theorem Steps.trans {c₁ c₂ c₃ : Term Var Loc × Store Var Loc}
    (h₁₂ : Steps c₁ c₂) (h₂₃ : Steps c₂ c₃) : Steps c₁ c₃ := Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Prepending a single step to a multi-step reduction. -/
theorem Steps.head {c₁ c₂ c₃ : Term Var Loc × Store Var Loc}
    (h₁₂ : Step c₁ c₂) (h₂₃ : Steps c₂ c₃) : Steps c₁ c₃ := Relation.ReflTransGen.head h₁₂ h₂₃

/-- A configuration is in normal form if it admits no further reduction step. -/
def IsNormalForm (c : Term Var Loc × Store Var Loc) : Prop := ∀ c', ¬ Step c c'

/-- Unfolding equation for `IsNormalForm`. -/
theorem isNormalForm_def (c : Term Var Loc × Store Var Loc) :
    IsNormalForm c ↔ ∀ c', ¬ Step c c' := by exact Iff.rfl

/-- A configuration terminates ($(M, S) \Downarrow$) if it reduces to some normal form. -/
def Terminates (c : Term Var Loc × Store Var Loc) : Prop := ∃ c', Steps c c' ∧ IsNormalForm c'

/-- Unfolding equation for `Terminates`. -/
theorem terminates_def (c : Term Var Loc × Store Var Loc) :
    Terminates c ↔ ∃ c', Steps c c' ∧ IsNormalForm c' := by exact Iff.rfl

end Semantics

private def Term.IsRedexShape : Term Var Loc → Prop
  | .app (.val (.lam _ _)) (.val _) | .deref _ | .assign _ _ _ | .alloc _ _ => True
  | _ => False

private theorem evalCtx_plug_redex_ne_val {E : EvalCtx Var Loc} {R : Term Var Loc}
    {V : Val Var Loc} (h : E.plug R = .val V) (hR : R.IsRedexShape) : False := by
  cases E with
  | hole =>
    cases R with
    | val _ => exact hR
    | app _ _ | alloc _ _ | assign _ _ _ | deref _ => simp at h
  | appR _ _ | appL _ _ => simp at h

private theorem redex_app_isVal {fn arg : Term Var Loc} (h : (Term.app fn arg).IsRedexShape) :
    (∃ V, fn = .val V) ∧ (∃ W, arg = .val W) := by
  rcases fn with V | _ | _ | _ | _ <;> try exact False.elim h
  rcases V with _ | ⟨x, M⟩ <;> try exact False.elim h
  rcases arg with W | _ | _ | _ | _ <;> try exact False.elim h
  exact ⟨⟨.lam x M, rfl⟩, ⟨W, rfl⟩⟩

private theorem evalCtx_hole_redex_eq {E : EvalCtx Var Loc} {R₁ R₂ : Term Var Loc}
    (h : R₁ = E.plug R₂) (hR₁ : R₁.IsRedexShape) (hR₂ : R₂.IsRedexShape) :
    E = .hole ∧ R₁ = R₂ := by
  cases E with
  | hole => exact ⟨rfl, h⟩
  | appR _ _ =>
    cases R₁ with
    | app fn arg =>
      rcases (redex_app_isVal hR₁).2 with ⟨W, rfl⟩
      simp only [EvalCtx.plug_appR, Term.app.injEq] at h
      exact False.elim (evalCtx_plug_redex_ne_val h.2.symm hR₂)
    | _ => simp at h
  | appL _ _ =>
    cases R₁ with
    | app fn arg =>
      rcases (redex_app_isVal hR₁).1 with ⟨V, rfl⟩
      simp only [EvalCtx.plug_appL, Term.app.injEq] at h
      exact False.elim (evalCtx_plug_redex_ne_val h.1.symm hR₂)
    | _ => simp at h

private theorem evalCtx_plug_redex_unique (E₁ : EvalCtx Var Loc) :
    ∀ {E₂ : EvalCtx Var Loc} {R₁ R₂ : Term Var Loc},
      E₁.plug R₁ = E₂.plug R₂ → R₁.IsRedexShape → R₂.IsRedexShape → E₁ = E₂ ∧ R₁ = R₂ := by
  induction E₁ with
  | hole =>
    intro _ _ _ h hR₁ hR₂
    have ⟨hE, hR⟩ := evalCtx_hole_redex_eq h hR₁ hR₂; exact ⟨hE.symm, hR⟩
  | appR _ _ ih =>
    intro E₂ _ _ h hR₁ hR₂
    cases E₂ with
    | hole => have ⟨hE, hR⟩ := evalCtx_hole_redex_eq h.symm hR₂ hR₁; exact ⟨hE, hR.symm⟩
    | appR _ _ =>
      simp only [EvalCtx.plug_appR, Term.app.injEq, Term.val.injEq] at h
      have ⟨hE, hR⟩ := ih h.2 hR₁ hR₂; exact ⟨by rw [h.1, hE], hR⟩
    | appL _ _ =>
      simp only [EvalCtx.plug_appR, EvalCtx.plug_appL, Term.app.injEq] at h
      exact False.elim (evalCtx_plug_redex_ne_val h.1.symm hR₂)
  | appL _ _ ih =>
    intro E₂ _ _ h hR₁ hR₂
    cases E₂ with
    | hole => have ⟨hE, hR⟩ := evalCtx_hole_redex_eq h.symm hR₂ hR₁; exact ⟨hE, hR.symm⟩
    | appR _ _ =>
      simp only [EvalCtx.plug_appL, EvalCtx.plug_appR, Term.app.injEq] at h
      exact False.elim (evalCtx_plug_redex_ne_val h.1 hR₁)
    | appL _ _ =>
      simp only [EvalCtx.plug_appL, Term.app.injEq] at h
      have ⟨hE, hR⟩ := ih h.1 hR₁ hR₂; exact ⟨by rw [hE, h.2], hR⟩

section Determinism

variable [DecidableEq Var] [DecidableEq Loc] [Infinite Var]

/-- Every value configuration is a normal form. -/
theorem isNormalForm_val (V : Val Var Loc) (S : Store Var Loc) : IsNormalForm (.val V, S) := by
  intro c' hstep
  generalize hcfg : (Term.val V, S) = c at hstep
  cases hstep <;> exact evalCtx_plug_redex_ne_val (Prod.mk.inj hcfg).1.symm trivial

/-- Every value configuration terminates in zero steps. -/
theorem terminates_val (V : Val Var Loc) (S : Store Var Loc) : Terminates (.val V, S) :=
  ⟨(.val V, S), Steps.refl _, isNormalForm_val V S⟩

/-- Small-step reduction in the $\lambda_\rho$-calculus is deterministic. -/
theorem Step.deterministic {c c₁ c₂ : Term Var Loc × Store Var Loc}
    (h₁ : Step c c₁) (h₂ : Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | beta E₁ x₁ M₁ V₁ S =>
    generalize hcfg : (E₁.plug (.app (.val (.lam x₁ M₁)) (.val V₁)), S) = c at h₂
    cases h₂ <;> rcases Prod.mk.inj hcfg with ⟨hM, hS⟩ <;> subst hS <;>
      have ⟨hE, hR⟩ := evalCtx_plug_redex_unique E₁ hM trivial trivial
    · rcases Term.app.inj hR with ⟨hfn, harg⟩
      rcases Val.lam.inj (Term.val.inj hfn) with ⟨hx, hbody⟩
      have hV := Term.val.inj harg; subst hE hx hbody hV; rfl
    all_goals cases hR
  | deref E₁ l₁ V₁ S hl₁ =>
    generalize hcfg : (E₁.plug (.deref l₁), S) = c at h₂
    cases h₂ <;> rcases Prod.mk.inj hcfg with ⟨hM, hS⟩ <;> subst hS <;>
      have ⟨hE, hR⟩ := evalCtx_plug_redex_unique E₁ hM trivial trivial
    · cases hR
    · have hl := Term.deref.inj hR; subst hE hl; rename_i hl₂; rw [hl₁] at hl₂; cases hl₂; rfl
    all_goals cases hR
  | assign E₁ l₁ V₁ M₁ S _ =>
    generalize hcfg : (E₁.plug (.assign l₁ V₁ M₁), S) = c at h₂
    cases h₂ <;> rcases Prod.mk.inj hcfg with ⟨hM, hS⟩ <;> subst hS <;>
      have ⟨hE, hR⟩ := evalCtx_plug_redex_unique E₁ hM trivial trivial
    · cases hR
    · cases hR
    · rcases Term.assign.inj hR with ⟨hl, hV, hbody⟩; subst hE hl hV hbody; rfl
    · cases hR
  | alloc E₁ S'₁ M₁ S _ =>
    generalize hcfg : (E₁.plug (.alloc S'₁ M₁), S) = c at h₂
    cases h₂ <;> rcases Prod.mk.inj hcfg with ⟨hM, hS⟩ <;> subst hS <;>
      have ⟨hE, hR⟩ := evalCtx_plug_redex_unique E₁ hM trivial trivial
    · cases hR
    · cases hR
    · cases hR
    · rcases Term.alloc.inj hR with ⟨hS', hbody⟩; subst hE hS' hbody; rfl

/-- Any configuration that steps to itself diverges (does not terminate). -/
theorem not_terminates_of_step_self {c : Term Var Loc × Store Var Loc} (hloop : Step c c) :
    ¬ Terminates c := by
  have heq : ∀ {c'}, Steps c c' → c' = c := by
    intro c' hsteps
    induction hsteps with
    | refl => rfl
    | tail _ hstep ih => subst ih; exact Step.deterministic hstep hloop
  rintro ⟨c', hsteps, hnf⟩
  have hc := heq hsteps; subst hc; exact hnf c' hloop

/-- Stepping deterministically preserves termination. -/
theorem terminates_iff_of_step {c₁ c₂ : Term Var Loc × Store Var Loc} (hstep : Step c₁ c₂) :
    Terminates c₁ ↔ Terminates c₂ := by
  constructor
  · rintro ⟨c', hsteps, hnf⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hstep', hrest⟩
    · exact False.elim (hnf c₂ hstep)
    · rw [Step.deterministic hstep' hstep] at hrest; exact ⟨c', hrest, hnf⟩
  · rintro ⟨c', hsteps, hnf⟩
    exact ⟨c', Steps.head hstep hsteps, hnf⟩

end Determinism

/-! ### Well-Scopedness and Contextual Equivalence -/

/-- Well-scopedness judgment $\phi, \sigma \vdash M$: the free variables of $M$ lie in $\phi$
and the free locations of $M$ lie in $\sigma$. -/
def WellScoped [DecidableEq Var] [DecidableEq Loc] (φ : Finset Var) (σ : Finset Loc)
    (M : Term Var Loc) : Prop := M.fv ⊆ φ ∧ M.locs ⊆ σ

/-- Unfolding equation for `WellScoped`. -/
theorem wellScoped_def [DecidableEq Var] [DecidableEq Loc] (φ : Finset Var) (σ : Finset Loc)
    (M : Term Var Loc) : WellScoped φ σ M ↔ M.fv ⊆ φ ∧ M.locs ⊆ σ := by exact Iff.rfl

/-- Weakening of well-scopedness with respect to variable and location contexts. -/
theorem WellScoped.mono [DecidableEq Var] [DecidableEq Loc] {φ₁ φ₂ : Finset Var}
    {σ₁ σ₂ : Finset Loc} {M : Term Var Loc} (h : WellScoped φ₁ σ₁ M)
    (hφ : φ₁ ⊆ φ₂) (hσ : σ₁ ⊆ σ₂) : WellScoped φ₂ σ₂ M := ⟨h.1.trans hφ, h.2.trans hσ⟩

section CtxEquivSec

variable [DecidableEq Var] [DecidableEq Loc] [Infinite Var]

/-- Contextual equivalence $\phi, \sigma \vdash M \simeq_{\mathrm{ctx}} N$: for every context $C$
binding $\phi$ and every store $S$ whose domain contains $\sigma$, $(C[M], S) \Downarrow$ iff
$(C[N], S) \Downarrow$. -/
def CtxEquiv (φ : Finset Var) (σ : Finset Loc) (M N : Term Var Loc) : Prop :=
  ∀ (C : Ctx Var Loc) (S : Store Var Loc),
    φ ⊆ C.boundVars → σ ⊆ S.dom → (Terminates (C.plug M, S) ↔ Terminates (C.plug N, S))

/-- Unfolding equation for `CtxEquiv`. -/
theorem ctxEquiv_def (φ : Finset Var) (σ : Finset Loc) (M N : Term Var Loc) :
    CtxEquiv φ σ M N ↔
      ∀ (C : Ctx Var Loc) (S : Store Var Loc),
        φ ⊆ C.boundVars → σ ⊆ S.dom → (Terminates (C.plug M, S) ↔ Terminates (C.plug N, S)) := by
  exact Iff.rfl

/-- Contextual equivalence is reflexive. -/
theorem CtxEquiv.refl (φ : Finset Var) (σ : Finset Loc) (M : Term Var Loc) :
    CtxEquiv φ σ M M := fun _ _ _ _ ↦ Iff.rfl

/-- Contextual equivalence is symmetric. -/
theorem CtxEquiv.symm {φ : Finset Var} {σ : Finset Loc} {M N : Term Var Loc}
    (h : CtxEquiv φ σ M N) : CtxEquiv φ σ N M := fun C S hφ hσ ↦ (h C S hφ hσ).symm

/-- Contextual equivalence is transitive. -/
theorem CtxEquiv.trans {φ : Finset Var} {σ : Finset Loc} {M N P : Term Var Loc}
    (h₁ : CtxEquiv φ σ M N) (h₂ : CtxEquiv φ σ N P) : CtxEquiv φ σ M P :=
  fun C S hφ hσ ↦ (h₁ C S hφ hσ).trans (h₂ C S hφ hσ)

/-- Contextual equivalence is an equivalence relation on $\lambda_\rho$-terms. -/
theorem CtxEquiv.equivalence (φ : Finset Var) (σ : Finset Loc) :
    Equivalence (CtxEquiv (Loc := Loc) φ σ) :=
  ⟨CtxEquiv.refl φ σ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Contextual equivalence is monotone in the variable and location interfaces. -/
theorem CtxEquiv.mono {φ₁ φ₂ : Finset Var} {σ₁ σ₂ : Finset Loc} {M N : Term Var Loc}
    (h : CtxEquiv φ₁ σ₁ M N) (hφ : φ₁ ⊆ φ₂) (hσ : σ₁ ⊆ σ₂) : CtxEquiv φ₂ σ₂ M N :=
  fun C S hC hS ↦ h C S (hφ.trans hC) (hσ.trans hS)

/-- Contextual equivalence is a congruence with respect to general contexts. -/
theorem CtxEquiv.congr {φ : Finset Var} {σ : Finset Loc} {M N : Term Var Loc}
    (D : Ctx Var Loc) (h : CtxEquiv φ σ M N) :
    CtxEquiv (φ \ D.boundVars) σ (D.plug M) (D.plug N) := by
  intro C S hC hS
  have hCD : φ ⊆ (C.comp D).boundVars := by
    intro x hx
    rw [Ctx.boundVars_comp, Finset.mem_union]
    by_cases hxD : x ∈ D.boundVars
    · exact Or.inr hxD
    · exact Or.inl (hC (Finset.mem_sdiff.mpr ⟨hx, hxD⟩))
  simpa only [Ctx.plug_comp] using h (C.comp D) S hCD hS

end CtxEquivSec

/-! ### Canonical Witnesses: Stateful Evaluation and Separation -/

/-- The identity abstraction value $\lambda x. x$. -/
def idVal (x : Var) : Val Var Loc := .lam x (.val (.var x))

/-- Unfolding equation for `idVal`. -/
theorem idVal_def (x : Var) : (idVal x : Val Var Loc) = .lam x (.val (.var x)) := by rfl

/-- The canonical diverging self-application term $\Omega = (\lambda x. x\,x)(\lambda x. x\,x)$. -/
def omegaTerm (x : Var) : Term Var Loc :=
  .app (.val (.lam x (.app (.val (.var x)) (.val (.var x)))))
    (.val (.lam x (.app (.val (.var x)) (.val (.var x)))))

/-- Unfolding equation for `omegaTerm`. -/
theorem omegaTerm_def (x : Var) :
    (omegaTerm x : Term Var Loc) =
      .app (.val (.lam x (.app (.val (.var x)) (.val (.var x)))))
        (.val (.lam x (.app (.val (.var x)) (.val (.var x))))) := by rfl

/-- A closed stateful computation exercising all four reduction rules (`alloc`, `assign`,
`deref`, and `beta`). -/
def storeExample (x : Var) (l : Loc) : Term Var Loc :=
  .alloc (.cons l (idVal x) .empty) (.assign l (idVal x) (.app (.deref l) (.val (idVal x))))

/-- Unfolding equation for `storeExample`. -/
theorem storeExample_def (x : Var) (l : Loc) :
    storeExample x l =
      .alloc (.cons l (idVal x) .empty)
        (.assign l (idVal x) (.app (.deref l) (.val (idVal x)))) := by rfl

/-- The identity value is closed and location-free. -/
theorem wellScoped_idVal [DecidableEq Var] [DecidableEq Loc] (x : Var) :
    WellScoped (Loc := Loc) ∅ ∅ (.val (idVal x)) := by simp [wellScoped_def, idVal_def]

/-- The term $\Omega$ is closed and location-free. -/
theorem wellScoped_omegaTerm [DecidableEq Var] [DecidableEq Loc] (x : Var) :
    WellScoped (Loc := Loc) ∅ ∅ (omegaTerm x) := by simp [wellScoped_def, omegaTerm_def]

/-- The stateful example term `storeExample x l` is closed and has no free locations. -/
theorem wellScoped_storeExample [DecidableEq Var] [DecidableEq Loc] (x : Var) (l : Loc) :
    WellScoped ∅ ∅ (storeExample x l) := by simp [wellScoped_def, storeExample_def, idVal_def]

section Witnesses

variable [DecidableEq Var] [DecidableEq Loc] [Infinite Var]

/-- `storeExample x l` reduces in four steps (`alloc`, `assign`, `deref`, `beta`) to
`(.val (idVal x), .cons l (idVal x) .empty)`. -/
theorem steps_storeExample (x : Var) (l : Loc) :
    Steps (storeExample x l, .empty) (.val (idVal x), .cons l (idVal x) .empty) := by
  let V : Val Var Loc := idVal x
  let S : Store Var Loc := .cons l V .empty
  have h₁ : Step (storeExample x l, .empty) (.assign l V (.app (.deref l) (.val V)), S) := by
    simpa [storeExample_def, V, S] using
      Step.alloc .hole S (.assign l V (.app (.deref l) (.val V))) .empty (by simp [S])
  have h₂ : Step (.assign l V (.app (.deref l) (.val V)), S) (.app (.deref l) (.val V), S) := by
    simpa [S] using Step.assign .hole l V (.app (.deref l) (.val V)) S (by simp [S])
  have h₃ : Step (.app (.deref l) (.val V), S) (.app (.val V) (.val V), S) := by
    simpa [S] using Step.deref (.appL .hole (.val V)) l V S (by simp [S])
  have h₄ : Step (.app (.val V) (.val V), S) (.val V, S) := by
    simpa [V, idVal_def] using Step.beta .hole x (.val (.var x)) V S
  exact Steps.head h₁ (Steps.head h₂ (Steps.head h₃ (Steps.single h₄)))

/-- The stateful example computation terminates from the empty store. -/
theorem terminates_storeExample (x : Var) (l : Loc) : Terminates (storeExample x l, .empty) :=
  ⟨(.val (idVal x), .cons l (idVal x) .empty), steps_storeExample x l,
    isNormalForm_val (idVal x) (.cons l (idVal x) .empty)⟩

/-- The term $\Omega$ steps to itself in any store. -/
theorem step_omegaTerm (x : Var) (S : Store Var Loc) : Step (omegaTerm x, S) (omegaTerm x, S) := by
  simpa [omegaTerm_def] using
    Step.beta .hole x (.app (.val (.var x)) (.val (.var x)))
      (.lam x (.app (.val (.var x)) (.val (.var x)))) S

/-- The term $\Omega$ diverges in every store. -/
theorem not_terminates_omegaTerm (x : Var) (S : Store Var Loc) : ¬ Terminates (omegaTerm x, S) :=
  not_terminates_of_step_self (step_omegaTerm x S)

/-- Non-triviality witness: the closed identity value and $\Omega$ are not contextually
equivalent. -/
theorem not_ctxEquiv_idVal_omegaTerm (x : Var) :
    ¬ CtxEquiv (Loc := Loc) ∅ ∅ (.val (idVal x)) (omegaTerm x) := by
  intro h
  have hiff := h .hole .empty (Finset.empty_subset _) (Finset.empty_subset _)
  simp only [Ctx.plug_hole] at hiff
  exact not_terminates_omegaTerm x .empty (hiff.mp (terminates_val (idVal x) .empty))

/-- Stateful separation witness: under location interface $\{\ell\}$, writing to $\ell$ and
dereferencing terminates whereas writing to $\ell$ and diverging does not. -/
theorem not_ctxEquiv_assign_store (x : Var) (l : Loc) :
    ¬ CtxEquiv ∅ {l} (.assign l (idVal x) (.deref l)) (.assign l (idVal x) (omegaTerm x)) := by
  intro h
  let S : Store Var Loc := .cons l (idVal x) .empty
  have hiff := h .hole S (Finset.empty_subset _) (by simp [S])
  simp only [Ctx.plug_hole] at hiff
  have hterm : Terminates (.assign l (idVal x) (.deref l), S) := by
    have h₁ : Step (.assign l (idVal x) (.deref l), S) (.deref l, S) := by
      simpa [S] using Step.assign .hole l (idVal x) (.deref l) S (by simp [S])
    have h₂ : Step (.deref l, S) (.val (idVal x), S) := by
      simpa [S] using Step.deref .hole l (idVal x) S (by simp [S])
    exact ⟨(.val (idVal x), S), Steps.head h₁ (Steps.single h₂), isNormalForm_val (idVal x) S⟩
  have hdiv : ¬ Terminates (.assign l (idVal x) (omegaTerm x), S) := by
    have h₁ : Step (.assign l (idVal x) (omegaTerm x), S) (omegaTerm x, S) := by
      simpa [S] using Step.assign .hole l (idVal x) (omegaTerm x) S (by simp [S])
    rw [terminates_iff_of_step h₁]; exact not_terminates_omegaTerm x S
  exact hdiv (hiff.mp hterm)

end Witnesses

end

end PaperLib.LambdaCalculus.LambdaRho
