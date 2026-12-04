module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Untyped Call-by-Value Lambda Calculus: Syntax and Alpha-Equivalence

This module formalizes the syntax, call-by-value values, evaluation and general contexts, free
variables, structural size, bijective variable permutations, and cofinite $\alpha$-equivalence of
the untyped $\lambda$-calculus.

## Main declarations

- `LambdaCalculus.CBV.Term`, `LambdaCalculus.CBV.Val`, `LambdaCalculus.CBV.EvalCtx`,
  `LambdaCalculus.CBV.Ctx`: terms, values, left-to-right call-by-value evaluation contexts, and
  general single-hole contexts, together with `Val.toTerm`, `Term.IsVal`, `EvalCtx.plug`,
  `EvalCtx.comp`, `Ctx.plug`, and `EvalCtx.toCtx`.
- `LambdaCalculus.CBV.Term.fv`, `LambdaCalculus.CBV.Val.fv`, `LambdaCalculus.CBV.EvalCtx.fv`,
  `LambdaCalculus.CBV.Ctx.fv`, `LambdaCalculus.CBV.Term.size`: free-variable sets and structural
  term size.
- `LambdaCalculus.CBV.Term.perm`, `LambdaCalculus.CBV.Val.perm`,
  `LambdaCalculus.CBV.EvalCtx.perm`: bijective variable permutations and their interaction with
  size, free variables, and context plugging.
- `LambdaCalculus.CBV.Term.EquivAlpha`, `LambdaCalculus.CBV.Val.EquivAlpha`,
  `LambdaCalculus.CBV.EvalCtx.EquivAlpha`: cofinite $\alpha$-equivalence on terms, values, and
  evaluation contexts, equivalence-relation properties, permutation equivariance, preservation of
  size and free variables, and inversion through evaluation-context plugging.

All proofs use only standard Lean axioms.

## Formalization Notes

`Term.EquivAlpha` (and consequently `Val.EquivAlpha` and `EvalCtx.EquivAlpha`) uses cofinite
quantification in `Term.EquivAlpha.lam` without requiring `[Infinite Var]` on the predicate itself.
The intended $\alpha$-equivalence semantics assumes `[Infinite Var]`, which is explicitly required
by `Term.EquivAlpha.size_eq`, `Term.EquivAlpha.fv_eq`, `Val.EquivAlpha.fv_eq`, and
`EvalCtx.EquivAlpha.fv_eq`; on a finite `Var`, choosing `L = Finset.univ` vacuously equates all
$\lambda$-abstractions.
-/

public section

namespace LambdaCalculus.CBV

universe u

variable {Var : Type u}

/-! ### Syntax: Terms, Values, Evaluation Contexts, and General Contexts -/

/-- Untyped $\lambda$-calculus terms over a variable type `Var`. -/
inductive Term (Var : Type u) : Type u
  | var (x : Var)
  | lam (x : Var) (body : Term Var)
  | app (fn arg : Term Var)
  deriving DecidableEq

/-- Call-by-value values: variables and $\lambda$-abstractions. -/
inductive Val (Var : Type u) : Type u
  | var (x : Var)
  | lam (x : Var) (body : Term Var)
  deriving DecidableEq

/-- Embed a call-by-value value into `Term`. -/
def Val.toTerm : Val Var → Term Var
  | .var x => .var x
  | .lam x body => .lam x body

/-- Embedding a variable value yields a variable term. -/
@[simp]
theorem Val.toTerm_var (x : Var) : (Val.var x).toTerm = .var x := by rfl

/-- Embedding an abstraction value yields an abstraction term. -/
@[simp]
theorem Val.toTerm_lam (x : Var) (body : Term Var) :
    (Val.lam x body).toTerm = .lam x body := by rfl

/-- The embedding `Val.toTerm` is injective. -/
theorem Val.toTerm_injective : Function.Injective (@Val.toTerm Var) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂ <;> cases h <;> rfl

/-- Two values have equal term embeddings iff they are equal. -/
@[simp]
theorem Val.toTerm_inj {v₁ v₂ : Val Var} : v₁.toTerm = v₂.toTerm ↔ v₁ = v₂ :=
  Val.toTerm_injective.eq_iff

/-- Predicate expressing that a term is a call-by-value value. -/
def Term.IsVal (M : Term Var) : Prop :=
  ∃ V : Val Var, M = V.toTerm

/-- Unfolding equation for `Term.IsVal`. -/
theorem Term.isVal_def (M : Term Var) : M.IsVal ↔ ∃ V : Val Var, M = V.toTerm :=
  Iff.rfl

/-- Every variable term is a value. -/
@[simp]
theorem Term.isVal_var (x : Var) : (Term.var x).IsVal :=
  ⟨.var x, by rfl⟩

/-- Every $\lambda$-abstraction term is a value. -/
@[simp]
theorem Term.isVal_lam (x : Var) (body : Term Var) : (Term.lam x body).IsVal :=
  ⟨.lam x body, by rfl⟩

/-- An application term is never a value. -/
@[simp]
theorem Term.not_isVal_app (M N : Term Var) : ¬ (Term.app M N).IsVal := by
  rintro ⟨V, hV⟩
  cases V <;> cases hV

/-- The term embedding of any value is a value. -/
@[simp]
theorem Term.isVal_toTerm (V : Val Var) : V.toTerm.IsVal :=
  ⟨V, rfl⟩

/-- Left-to-right call-by-value evaluation contexts $E ::= [\cdot] \mid V\,E \mid E\,M$. -/
inductive EvalCtx (Var : Type u) : Type u
  | hole
  | appR (V : Val Var) (E : EvalCtx Var)
  | appL (E : EvalCtx Var) (M : Term Var)
  deriving DecidableEq

/-- Plug a term into the unique hole of an evaluation context. -/
def EvalCtx.plug : EvalCtx Var → Term Var → Term Var
  | .hole, M => M
  | .appR V E, M => .app V.toTerm (E.plug M)
  | .appL E N, M => .app (E.plug M) N

/-- Plugging into the empty evaluation context returns the term unchanged. -/
@[simp]
theorem EvalCtx.plug_hole (M : Term Var) : EvalCtx.hole.plug M = M := by rfl

/-- Plugging into `EvalCtx.appR V E` applies `V` to `E.plug M`. -/
@[simp]
theorem EvalCtx.plug_appR (V : Val Var) (E : EvalCtx Var) (M : Term Var) :
    (EvalCtx.appR V E).plug M = .app V.toTerm (E.plug M) := by rfl

/-- Plugging into `EvalCtx.appL E N` applies `E.plug M` to `N`. -/
@[simp]
theorem EvalCtx.plug_appL (E : EvalCtx Var) (N M : Term Var) :
    (EvalCtx.appL E N).plug M = .app (E.plug M) N := by rfl

/-- Composition of two evaluation contexts, inserting the second into the hole of the first. -/
def EvalCtx.comp : EvalCtx Var → EvalCtx Var → EvalCtx Var
  | .hole, E₂ => E₂
  | .appR V E₁, E₂ => .appR V (E₁.comp E₂)
  | .appL E₁ N, E₂ => .appL (E₁.comp E₂) N

/-- Left identity of evaluation context composition. -/
@[simp]
theorem EvalCtx.comp_hole (E : EvalCtx Var) : EvalCtx.hole.comp E = E := by rfl

/-- Composition distributes over `EvalCtx.appR`. -/
@[simp]
theorem EvalCtx.comp_appR (V : Val Var) (E₁ E₂ : EvalCtx Var) :
    (EvalCtx.appR V E₁).comp E₂ = .appR V (E₁.comp E₂) := by rfl

/-- Composition distributes over `EvalCtx.appL`. -/
@[simp]
theorem EvalCtx.comp_appL (E₁ : EvalCtx Var) (N : Term Var) (E₂ : EvalCtx Var) :
    (EvalCtx.appL E₁ N).comp E₂ = .appL (E₁.comp E₂) N := by rfl

/-- Right identity of evaluation context composition. -/
@[simp]
theorem EvalCtx.comp_hole_right (E : EvalCtx Var) : E.comp .hole = E := by
  induction E with
  | hole => rfl
  | appR V E ih => simp [ih]
  | appL E N ih => simp [ih]

/-- Associativity of evaluation context composition. -/
theorem EvalCtx.comp_assoc (E₁ E₂ E₃ : EvalCtx Var) :
    (E₁.comp E₂).comp E₃ = E₁.comp (E₂.comp E₃) := by
  induction E₁ with
  | hole => rfl
  | appR V E₁ ih => simp [ih]
  | appL E₁ N ih => simp [ih]

/-- Plugging into a composed evaluation context equals iterated plugging. -/
@[simp]
theorem EvalCtx.plug_comp (E₁ E₂ : EvalCtx Var) (M : Term Var) :
    (E₁.comp E₂).plug M = E₁.plug (E₂.plug M) := by
  induction E₁ with
  | hole => rfl
  | appR V E₁ ih => simp [ih]
  | appL E₁ N ih => simp [ih]

/-- General single-hole contexts for untyped $\lambda$-terms. -/
inductive Ctx (Var : Type u) : Type u
  | hole
  | lam (x : Var) (C : Ctx Var)
  | appR (M : Term Var) (C : Ctx Var)
  | appL (C : Ctx Var) (M : Term Var)
  deriving DecidableEq

/-- Plug a term into the hole of a general context (variable-capturing). -/
def Ctx.plug : Ctx Var → Term Var → Term Var
  | .hole, M => M
  | .lam x C, M => .lam x (C.plug M)
  | .appR N C, M => .app N (C.plug M)
  | .appL C N, M => .app (C.plug M) N

/-- Plugging into the empty general context returns the term unchanged. -/
@[simp]
theorem Ctx.plug_hole (M : Term Var) : Ctx.hole.plug M = M := by rfl

/-- Plugging into a $\lambda$-context binds the variable around the plugged body. -/
@[simp]
theorem Ctx.plug_lam (x : Var) (C : Ctx Var) (M : Term Var) :
    (Ctx.lam x C).plug M = .lam x (C.plug M) := by rfl

/-- Plugging into a right-application general context. -/
@[simp]
theorem Ctx.plug_appR (N : Term Var) (C : Ctx Var) (M : Term Var) :
    (Ctx.appR N C).plug M = .app N (C.plug M) := by rfl

/-- Plugging into a left-application general context. -/
@[simp]
theorem Ctx.plug_appL (C : Ctx Var) (N M : Term Var) :
    (Ctx.appL C N).plug M = .app (C.plug M) N := by rfl

/-- Embed an evaluation context as a general context. -/
def EvalCtx.toCtx : EvalCtx Var → Ctx Var
  | .hole => .hole
  | .appR V E => .appR V.toTerm E.toCtx
  | .appL E N => .appL E.toCtx N

/-- The empty evaluation context embeds to the empty general context. -/
@[simp]
theorem EvalCtx.toCtx_hole : (EvalCtx.hole : EvalCtx Var).toCtx = .hole := by rfl

/-- Embedding commutes with `EvalCtx.appR`. -/
@[simp]
theorem EvalCtx.toCtx_appR (V : Val Var) (E : EvalCtx Var) :
    (EvalCtx.appR V E).toCtx = .appR V.toTerm E.toCtx := by rfl

/-- Embedding commutes with `EvalCtx.appL`. -/
@[simp]
theorem EvalCtx.toCtx_appL (E : EvalCtx Var) (N : Term Var) :
    (EvalCtx.appL E N).toCtx = .appL E.toCtx N := by rfl

/-- Plugging into `E.toCtx` agrees with plugging into `E`. -/
@[simp]
theorem EvalCtx.toCtx_plug (E : EvalCtx Var) (M : Term Var) :
    E.toCtx.plug M = E.plug M := by
  induction E with
  | hole => rfl
  | appR V E ih => simp [ih]
  | appL E N ih => simp [ih]

/-! ### Free Variables, Structural Size, and Variable Permutations -/

/-- The finite set of free variables of a term. -/
def Term.fv [DecidableEq Var] : Term Var → Finset Var
  | .var x => {x}
  | .lam x body => body.fv.erase x
  | .app fn arg => fn.fv ∪ arg.fv

/-- Free variables of a variable term. -/
@[simp]
theorem Term.fv_var [DecidableEq Var] (x : Var) : (Term.var x).fv = {x} := by rfl

/-- Free variables of a $\lambda$-abstraction term. -/
@[simp]
theorem Term.fv_lam [DecidableEq Var] (x : Var) (body : Term Var) :
    (Term.lam x body).fv = body.fv.erase x := by rfl

/-- Free variables of an application term. -/
@[simp]
theorem Term.fv_app [DecidableEq Var] (fn arg : Term Var) :
    (Term.app fn arg).fv = fn.fv ∪ arg.fv := by rfl

/-- The finite set of free variables of a value. -/
def Val.fv [DecidableEq Var] : Val Var → Finset Var
  | .var x => {x}
  | .lam x body => body.fv.erase x

/-- Free variables of a variable value. -/
@[simp]
theorem Val.fv_var [DecidableEq Var] (x : Var) : (Val.var x).fv = {x} := by rfl

/-- Free variables of an abstraction value. -/
@[simp]
theorem Val.fv_lam [DecidableEq Var] (x : Var) (body : Term Var) :
    (Val.lam x body).fv = body.fv.erase x := by rfl

/-- The free variables of `V.toTerm` coincide with `V.fv`. -/
@[simp]
theorem Val.fv_toTerm [DecidableEq Var] (V : Val Var) : V.toTerm.fv = V.fv := by
  cases V <;> rfl

/-- The finite set of free variables of an evaluation context. -/
def EvalCtx.fv [DecidableEq Var] : EvalCtx Var → Finset Var
  | .hole => ∅
  | .appR V E => V.fv ∪ E.fv
  | .appL E M => E.fv ∪ M.fv

/-- Free variables of the empty evaluation context. -/
@[simp]
theorem EvalCtx.fv_hole [DecidableEq Var] : (EvalCtx.hole : EvalCtx Var).fv = ∅ := by rfl

/-- Free variables of `EvalCtx.appR V E`. -/
@[simp]
theorem EvalCtx.fv_appR [DecidableEq Var] (V : Val Var) (E : EvalCtx Var) :
    (EvalCtx.appR V E).fv = V.fv ∪ E.fv := by rfl

/-- Free variables of `EvalCtx.appL E M`. -/
@[simp]
theorem EvalCtx.fv_appL [DecidableEq Var] (E : EvalCtx Var) (M : Term Var) :
    (EvalCtx.appL E M).fv = E.fv ∪ M.fv := by rfl

/-- Plugging a term into an evaluation context takes the union of free variables. -/
@[simp]
theorem EvalCtx.fv_plug [DecidableEq Var] (E : EvalCtx Var) (M : Term Var) :
    (E.plug M).fv = E.fv ∪ M.fv := by
  induction E with
  | hole => simp
  | appR V E ih =>
    simp [ih, Finset.union_assoc]
  | appL E N ih =>
    simp only [EvalCtx.plug_appL, Term.fv_app, EvalCtx.fv_appL, ih]
    ac_rfl

/-- The finite set of free variables of a general context. -/
def Ctx.fv [DecidableEq Var] : Ctx Var → Finset Var
  | .hole => ∅
  | .lam x C => C.fv.erase x
  | .appR M C => M.fv ∪ C.fv
  | .appL C M => C.fv ∪ M.fv

/-- Free variables of the empty general context. -/
@[simp]
theorem Ctx.fv_hole [DecidableEq Var] : (Ctx.hole : Ctx Var).fv = ∅ := by rfl

/-- Free variables of `Ctx.lam x C`. -/
@[simp]
theorem Ctx.fv_lam [DecidableEq Var] (x : Var) (C : Ctx Var) :
    (Ctx.lam x C).fv = C.fv.erase x := by rfl

/-- Free variables of `Ctx.appR M C`. -/
@[simp]
theorem Ctx.fv_appR [DecidableEq Var] (M : Term Var) (C : Ctx Var) :
    (Ctx.appR M C).fv = M.fv ∪ C.fv := by rfl

/-- Free variables of `Ctx.appL C M`. -/
@[simp]
theorem Ctx.fv_appL [DecidableEq Var] (C : Ctx Var) (M : Term Var) :
    (Ctx.appL C M).fv = C.fv ∪ M.fv := by rfl

/-- Structural size of a term. -/
def Term.size : Term Var → ℕ
  | .var _ => 1
  | .lam _ body => 1 + body.size
  | .app fn arg => 1 + fn.size + arg.size

/-- Structural size of a variable term is `1`. -/
@[simp]
theorem Term.size_var (x : Var) : (Term.var x).size = 1 := by rfl

/-- Structural size of a $\lambda$-abstraction. -/
@[simp]
theorem Term.size_lam (x : Var) (body : Term Var) :
    (Term.lam x body).size = 1 + body.size := by rfl

/-- Structural size of an application. -/
@[simp]
theorem Term.size_app (fn arg : Term Var) :
    (Term.app fn arg).size = 1 + fn.size + arg.size := by rfl

/-- Every term has strictly positive structural size. -/
theorem Term.size_pos (M : Term Var) : 0 < M.size := by
  cases M <;> simp <;> omega

/-- Action of a variable permutation on a term (renaming both free and bound occurrences). -/
def Term.perm (π : Equiv.Perm Var) : Term Var → Term Var
  | .var x => .var (π x)
  | .lam x body => .lam (π x) (body.perm π)
  | .app fn arg => .app (fn.perm π) (arg.perm π)

/-- Variable permutation on a variable term. -/
@[simp]
theorem Term.perm_var (π : Equiv.Perm Var) (x : Var) :
    (Term.var x).perm π = .var (π x) := by rfl

/-- Variable permutation on a $\lambda$-abstraction. -/
@[simp]
theorem Term.perm_lam (π : Equiv.Perm Var) (x : Var) (body : Term Var) :
    (Term.lam x body).perm π = .lam (π x) (body.perm π) := by rfl

/-- Variable permutation on an application. -/
@[simp]
theorem Term.perm_app (π : Equiv.Perm Var) (fn arg : Term Var) :
    (Term.app fn arg).perm π = .app (fn.perm π) (arg.perm π) := by rfl

/-- The identity permutation acts trivially on terms. -/
@[simp]
theorem Term.perm_one (M : Term Var) : M.perm 1 = M := by
  induction M with
  | var x => rfl
  | lam x body ih => simp [ih]
  | app fn arg ih₁ ih₂ => simp [ih₁, ih₂]

/-- Permutation action on terms is compatible with composition of permutations. -/
theorem Term.perm_mul (π₁ π₂ : Equiv.Perm Var) (M : Term Var) :
    (M.perm π₂).perm π₁ = M.perm (π₁ * π₂) := by
  induction M with
  | var x => rfl
  | lam x body ih => simp [ih]
  | app fn arg ih₁ ih₂ => simp [ih₁, ih₂]

/-- Applying a permutation and its inverse recovers the original term. -/
@[simp]
theorem Term.perm_symm_perm (π : Equiv.Perm Var) (M : Term Var) :
    (M.perm π).perm π.symm = M := by
  rw [Term.perm_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, Term.perm_one]

/-- Applying the inverse permutation then the permutation recovers the original term. -/
@[simp]
theorem Term.perm_perm_symm (π : Equiv.Perm Var) (M : Term Var) :
    (M.perm π.symm).perm π = M := by
  rw [Term.perm_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, Term.perm_one]

/-- Variable permutations preserve term size. -/
@[simp]
theorem Term.size_perm (π : Equiv.Perm Var) (M : Term Var) :
    (M.perm π).size = M.size := by
  induction M with
  | var x => rfl
  | lam x body ih => simp [ih]
  | app fn arg ih₁ ih₂ => simp [ih₁, ih₂]

/-- Variable permutations map free variables by `Finset.image`. -/
theorem Term.fv_perm [DecidableEq Var] (π : Equiv.Perm Var) (M : Term Var) :
    (M.perm π).fv = M.fv.image π := by
  induction M with
  | var x => simp
  | lam x body ih =>
    ext y
    simp only [Term.perm_lam, Term.fv_lam, ih, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hy, a, ha, rfl⟩
      refine ⟨a, ⟨?_, ha⟩, rfl⟩
      intro hax
      exact hy (congrArg π hax)
    · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
      exact ⟨fun h => hax (π.injective h), a, ha, rfl⟩
  | app fn arg ih₁ ih₂ =>
    simp [ih₁, ih₂, Finset.image_union]

/-- Membership of `π x` in the free variables of `M.perm π`. -/
@[simp]
theorem Term.mem_fv_perm_apply [DecidableEq Var] (π : Equiv.Perm Var) (M : Term Var) (x : Var) :
    π x ∈ (M.perm π).fv ↔ x ∈ M.fv := by
  rw [Term.fv_perm, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [π.injective h] at ha
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Membership of `y` in the free variables of `M.perm π`. -/
theorem Term.mem_fv_perm_iff [DecidableEq Var] (π : Equiv.Perm Var) (M : Term Var) (y : Var) :
    y ∈ (M.perm π).fv ↔ π.symm y ∈ M.fv := by
  have h := Term.mem_fv_perm_apply π M (π.symm y)
  simpa using h

/-- Action of a variable permutation on a value. -/
def Val.perm (π : Equiv.Perm Var) : Val Var → Val Var
  | .var x => .var (π x)
  | .lam x body => .lam (π x) (body.perm π)

/-- Variable permutation on a variable value. -/
@[simp]
theorem Val.perm_var (π : Equiv.Perm Var) (x : Var) :
    (Val.var x).perm π = .var (π x) := by rfl

/-- Variable permutation on an abstraction value. -/
@[simp]
theorem Val.perm_lam (π : Equiv.Perm Var) (x : Var) (body : Term Var) :
    (Val.lam x body).perm π = .lam (π x) (body.perm π) := by rfl

/-- Value embedding commutes with variable permutation. -/
@[simp]
theorem Val.toTerm_perm (π : Equiv.Perm Var) (V : Val Var) :
    (V.perm π).toTerm = V.toTerm.perm π := by
  cases V <;> rfl

/-- Identity permutation acts trivially on values. -/
@[simp]
theorem Val.perm_one (V : Val Var) : V.perm 1 = V := by
  cases V <;> simp

/-- Permutation action on values is compatible with composition. -/
theorem Val.perm_mul (π₁ π₂ : Equiv.Perm Var) (V : Val Var) :
    (V.perm π₂).perm π₁ = V.perm (π₁ * π₂) := by
  cases V <;> simp [Term.perm_mul]

/-- Free variables of a permuted value. -/
theorem Val.fv_perm [DecidableEq Var] (π : Equiv.Perm Var) (V : Val Var) :
    (V.perm π).fv = V.fv.image π := by
  rw [← Val.fv_toTerm, Val.toTerm_perm, Term.fv_perm, Val.fv_toTerm]

/-- Membership of `π x` in the free variables of `V.perm π`. -/
@[simp]
theorem Val.mem_fv_perm_apply [DecidableEq Var] (π : Equiv.Perm Var) (V : Val Var) (x : Var) :
    π x ∈ (V.perm π).fv ↔ x ∈ V.fv := by
  rw [← Val.fv_toTerm, Val.toTerm_perm, Term.mem_fv_perm_apply, Val.fv_toTerm]

/-- Action of a variable permutation on an evaluation context. -/
def EvalCtx.perm (π : Equiv.Perm Var) : EvalCtx Var → EvalCtx Var
  | .hole => .hole
  | .appR V E => .appR (V.perm π) (E.perm π)
  | .appL E M => .appL (E.perm π) (M.perm π)

/-- Variable permutation on the empty evaluation context. -/
@[simp]
theorem EvalCtx.perm_hole (π : Equiv.Perm Var) :
    (EvalCtx.hole : EvalCtx Var).perm π = .hole := by rfl

/-- Variable permutation on `EvalCtx.appR`. -/
@[simp]
theorem EvalCtx.perm_appR (π : Equiv.Perm Var) (V : Val Var) (E : EvalCtx Var) :
    (EvalCtx.appR V E).perm π = .appR (V.perm π) (E.perm π) := by rfl

/-- Variable permutation on `EvalCtx.appL`. -/
@[simp]
theorem EvalCtx.perm_appL (π : Equiv.Perm Var) (E : EvalCtx Var) (M : Term Var) :
    (EvalCtx.appL E M).perm π = .appL (E.perm π) (M.perm π) := by rfl

/-- Identity permutation acts trivially on evaluation contexts. -/
@[simp]
theorem EvalCtx.perm_one (E : EvalCtx Var) : E.perm 1 = E := by
  induction E with
  | hole => rfl
  | appR V E ih => simp [ih]
  | appL E M ih => simp [ih]

/-- Permutation action on evaluation contexts is compatible with composition. -/
theorem EvalCtx.perm_mul (π₁ π₂ : Equiv.Perm Var) (E : EvalCtx Var) :
    (E.perm π₂).perm π₁ = E.perm (π₁ * π₂) := by
  induction E with
  | hole => rfl
  | appR V E ih => simp [Val.perm_mul, ih]
  | appL E M ih => simp [Term.perm_mul, ih]

/-- Plugging commutes with variable permutations. -/
theorem EvalCtx.plug_perm (π : Equiv.Perm Var) (E : EvalCtx Var) (M : Term Var) :
    (E.perm π).plug (M.perm π) = (E.plug M).perm π := by
  induction E with
  | hole => rfl
  | appR V E ih => simp [ih]
  | appL E N ih => simp [ih]

/-- Free variables of a permuted evaluation context. -/
theorem EvalCtx.fv_perm [DecidableEq Var] (π : Equiv.Perm Var) (E : EvalCtx Var) :
    (E.perm π).fv = E.fv.image π := by
  induction E with
  | hole => simp
  | appR V E ih => simp [Val.fv_perm, ih, Finset.image_union]
  | appL E M ih => simp [Term.fv_perm, ih, Finset.image_union]

/-- Membership of `π x` in the free variables of `E.perm π`. -/
@[simp]
theorem EvalCtx.mem_fv_perm_apply [DecidableEq Var] (π : Equiv.Perm Var) (E : EvalCtx Var)
    (x : Var) : π x ∈ (E.perm π).fv ↔ x ∈ E.fv := by
  rw [EvalCtx.fv_perm, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [π.injective h] at ha
  · intro hx
    exact ⟨x, hx, rfl⟩

/-! ### Cofinite $\alpha$-Equivalence -/

/-- Cofinite $\alpha$-equivalence on terms.

The `lam` constructor quantifies over all variables outside a finite set `L : Finset Var`.
The intended semantics requires `[Infinite Var]` (as assumed in `Term.EquivAlpha.size_eq` and
`Term.EquivAlpha.fv_eq`); if `Var` is finite, taking `L = Finset.univ` vacuously relates any two
$\lambda$-abstractions. -/
inductive Term.EquivAlpha [DecidableEq Var] : Term Var → Term Var → Prop
  | var (x : Var) : Term.EquivAlpha (.var x) (.var x)
  | app {M₁ M₂ N₁ N₂ : Term Var} :
      Term.EquivAlpha M₁ M₂ → Term.EquivAlpha N₁ N₂ →
      Term.EquivAlpha (.app M₁ N₁) (.app M₂ N₂)
  | lam {x₁ x₂ : Var} {M₁ M₂ : Term Var} (L : Finset Var) :
      (∀ z, z ∉ L →
        Term.EquivAlpha (M₁.perm (Equiv.swap x₁ z)) (M₂.perm (Equiv.swap x₂ z))) →
      Term.EquivAlpha (.lam x₁ M₁) (.lam x₂ M₂)

private theorem perm_mul_swap [DecidableEq Var] (π : Equiv.Perm Var) (x z : Var) :
    π * Equiv.swap x z = Equiv.swap (π x) (π z) * π := by
  ext y
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs with h₁ h₂ <;> simp_all

/-- $\alpha$-equivalence is reflexive. -/
theorem Term.EquivAlpha.refl [DecidableEq Var] (M : Term Var) : M.EquivAlpha M := by
  suffices ∀ n (M : Term Var), M.size ≤ n → M.EquivAlpha M from this M.size M le_rfl
  intro n
  induction n with
  | zero =>
    intro M hM
    exact absurd hM (Nat.not_le_of_lt M.size_pos)
  | succ n ih =>
    intro M hM
    cases M with
    | var x => exact .var x
    | app M₁ M₂ =>
      simp only [Term.size_app] at hM
      exact .app (ih M₁ (by omega)) (ih M₂ (by omega))
    | lam x body =>
      simp only [Term.size_lam] at hM
      refine .lam ∅ fun z _ => ih (body.perm (Equiv.swap x z)) ?_
      rw [Term.size_perm]
      omega

/-- $\alpha$-equivalence is symmetric. -/
theorem Term.EquivAlpha.symm [DecidableEq Var] {M₁ M₂ : Term Var} (h : M₁.EquivAlpha M₂) :
    M₂.EquivAlpha M₁ := by
  induction h with
  | var x => exact .var x
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam L _ ih => exact .lam L fun z hz => ih z hz

/-- $\alpha$-equivalence is transitive. -/
theorem Term.EquivAlpha.trans [DecidableEq Var] {M₁ M₂ M₃ : Term Var}
    (h₁₂ : M₁.EquivAlpha M₂) (h₂₃ : M₂.EquivAlpha M₃) : M₁.EquivAlpha M₃ := by
  induction h₁₂ generalizing M₃ with
  | var x => exact h₂₃
  | app _ _ ih₁ ih₂ =>
    cases h₂₃ with
    | app h₁ h₂ => exact .app (ih₁ h₁) (ih₂ h₂)
  | lam L₁ _ ih =>
    cases h₂₃ with
    | lam L₂ h₂ =>
      refine .lam (L₁ ∪ L₂) fun z hz => ?_
      simp only [Finset.mem_union, not_or] at hz
      exact ih z hz.1 (h₂ z hz.2)

/-- $\alpha$-equivalence is equivariant under variable permutations. -/
theorem Term.EquivAlpha.perm [DecidableEq Var] {M₁ M₂ : Term Var} (π : Equiv.Perm Var)
    (h : M₁.EquivAlpha M₂) : (M₁.perm π).EquivAlpha (M₂.perm π) := by
  induction h with
  | var x => exact .var (π x)
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam L _ ih =>
    refine .lam (L.image π) fun z hz => ?_
    have hz' : π.symm z ∉ L := fun hmem =>
      hz (Finset.mem_image.mpr ⟨π.symm z, hmem, by simp⟩)
    have hstep := ih (π.symm z) hz'
    have heq : ∀ (x : Var) (M : Term Var),
        (M.perm (Equiv.swap x (π.symm z))).perm π =
          (M.perm π).perm (Equiv.swap (π x) z) := by
      intro x M
      rw [Term.perm_mul, Term.perm_mul]
      have hconj := perm_mul_swap π x (π.symm z)
      simp only [Equiv.apply_symm_apply] at hconj
      rw [hconj]
    rw [← heq, ← heq]
    exact hstep

/-- $\alpha$-equivalent terms have the same structural size. -/
theorem Term.EquivAlpha.size_eq [DecidableEq Var] [Infinite Var] {M₁ M₂ : Term Var}
    (h : M₁.EquivAlpha M₂) : M₁.size = M₂.size := by
  induction h with
  | var _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam L _ ih =>
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset L
    have := ih w hw
    simpa [Term.size_perm] using this

/-- $\alpha$-equivalent terms have identical free variable sets. -/
theorem Term.EquivAlpha.fv_eq [DecidableEq Var] [Infinite Var] {M₁ M₂ : Term Var}
    (h : M₁.EquivAlpha M₂) : M₁.fv = M₂.fv := by
  induction h with
  | var _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ M₁ M₂ L _ ih =>
    ext y
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (L ∪ {x₁, x₂, y} ∪ M₁.fv ∪ M₂.fv)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases hz with ⟨⟨⟨hzL, hzx₁, hzx₂, hzy⟩, hzM₁⟩, hzM₂⟩
    have hfv := ih z hzL
    have haux : ∀ (x : Var) (M : Term Var), z ∉ M.fv → z ≠ y →
        (y ∈ M.fv.erase x ↔ y ∈ (M.perm (Equiv.swap x z)).fv) := by
      intro x M hzM hzy'
      rw [Finset.mem_erase, Term.mem_fv_perm_iff, Equiv.symm_swap]
      by_cases hyx : y = x
      · subst hyx
        simp [Equiv.swap_apply_left, hzM]
      · have hyz : y ≠ z := hzy'.symm
        simp [hyx, Equiv.swap_apply_of_ne_of_ne hyx hyz]
    simp only [Term.fv_lam]
    rw [haux x₁ M₁ hzM₁ hzy, haux x₂ M₂ hzM₂ hzy, hfv]

/-- Permuting a term by a permutation that fixes all free variables yields an $\alpha$-equivalent
term. -/
theorem Term.equivAlpha_perm_of_eqOn_fv [DecidableEq Var] (M : Term Var) (π : Equiv.Perm Var)
    (hπ : ∀ x ∈ M.fv, π x = x) : (M.perm π).EquivAlpha M := by
  suffices ∀ n (M : Term Var) (π : Equiv.Perm Var),
      M.size ≤ n → (∀ x ∈ M.fv, π x = x) → (M.perm π).EquivAlpha M from
    this M.size M π le_rfl hπ
  intro n
  induction n with
  | zero =>
    intro M _ hM _
    exact absurd hM (Nat.not_le_of_lt M.size_pos)
  | succ n ih =>
    intro M π hM hπ
    cases M with
    | var x =>
      simp only [Term.fv_var, Finset.mem_singleton] at hπ
      simp [hπ x rfl, Term.EquivAlpha.refl]
    | app M₁ M₂ =>
      simp only [Term.size_app] at hM
      simp only [Term.fv_app, Finset.mem_union] at hπ
      exact .app
        (ih M₁ π (by omega) fun x hx => hπ x (.inl hx))
        (ih M₂ π (by omega) fun x hx => hπ x (.inr hx))
    | lam x body =>
      simp only [Term.size_lam] at hM
      simp only [Term.fv_lam, Finset.mem_erase] at hπ
      refine .lam ({x, π x} ∪ body.fv) fun z hz => ?_
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hz with ⟨⟨hzx, hzπx⟩, hzbody⟩
      let σ : Equiv.Perm Var := Equiv.swap (π x) z * π * Equiv.swap x z
      have heq : (body.perm π).perm (Equiv.swap (π x) z) =
          (body.perm (Equiv.swap x z)).perm σ := by
        rw [Term.perm_mul, Term.perm_mul]
        congr 1
        ext y
        simp [σ, Equiv.Perm.mul_apply]
      rw [heq]
      refine ih (body.perm (Equiv.swap x z)) σ (by rw [Term.size_perm]; omega) ?_
      intro y hy
      rw [Term.mem_fv_perm_iff, Equiv.symm_swap] at hy
      by_cases hyz : y = z
      · subst hyz
        simp [σ, Equiv.Perm.mul_apply]
      · have hyx : y ≠ x := by
          intro h
          subst h
          rw [Equiv.swap_apply_left] at hy
          exact hzbody hy
        rw [Equiv.swap_apply_of_ne_of_ne hyx hyz] at hy
        have hπy : π y = y := hπ y ⟨hyx, hy⟩
        have hyπx : y ≠ π x := by
          intro h
          apply hyx
          exact π.injective (hπy.trans h)
        simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz, hπy,
          Equiv.swap_apply_of_ne_of_ne hyπx hyz]

/-- Two permutations agreeing on `M.fv` produce $\alpha$-equivalent results. -/
theorem Term.equivAlpha_perm_congr [DecidableEq Var] (M : Term Var) (π₁ π₂ : Equiv.Perm Var)
    (h : ∀ x ∈ M.fv, π₁ x = π₂ x) : (M.perm π₁).EquivAlpha (M.perm π₂) := by
  have haux : (M.perm π₂).perm (π₁ * π₂.symm) = M.perm π₁ := by
    rw [Term.perm_mul, mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]
  rw [← haux]
  refine Term.equivAlpha_perm_of_eqOn_fv (M.perm π₂) (π₁ * π₂.symm) ?_
  intro y hy
  rw [Term.mem_fv_perm_iff] at hy
  simp only [Equiv.Perm.mul_apply]
  rw [h (π₂.symm y) hy, Equiv.apply_symm_apply]

/-- $\alpha$-congruence for $\lambda$-abstractions with the same binder. -/
theorem Term.EquivAlpha.lam_congr [DecidableEq Var] {x : Var} {M₁ M₂ : Term Var}
    (h : M₁.EquivAlpha M₂) : (Term.lam x M₁).EquivAlpha (Term.lam x M₂) :=
  .lam ∅ fun z _ => h.perm (Equiv.swap x z)

/-- Renaming a bound variable to a fresh variable yields an $\alpha$-equivalent abstraction. -/
theorem Term.EquivAlpha.lam_swap [DecidableEq Var] (x z : Var) (body : Term Var)
    (hz : z ∉ body.fv) :
    (Term.lam x body).EquivAlpha (Term.lam z (body.perm (Equiv.swap x z))) := by
  refine .lam ({x, z} ∪ body.fv) fun w hw => ?_
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  rcases hw with ⟨⟨hwx, hwz⟩, hwbody⟩
  rw [Term.perm_mul]
  refine Term.equivAlpha_perm_congr body (Equiv.swap x w) (Equiv.swap z w * Equiv.swap x z) ?_
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    simp [Equiv.Perm.mul_apply]
  · have hyz : y ≠ z := fun h => hz (h ▸ hy)
    have hyw : y ≠ w := fun h => hwbody (h ▸ hy)
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyw,
      Equiv.swap_apply_of_ne_of_ne hyx hyz, Equiv.swap_apply_of_ne_of_ne hyz hyw]

/-- $\alpha$-equivalence preserves the `IsVal` predicate. -/
theorem Term.EquivAlpha.isVal_iff [DecidableEq Var] {M₁ M₂ : Term Var} (h : M₁.EquivAlpha M₂) :
    M₁.IsVal ↔ M₂.IsVal := by
  cases h <;> simp

/-- $\alpha$-equivalence with a variable term holds only for the identical variable. -/
@[simp]
theorem Term.equivAlpha_var_left_iff [DecidableEq Var] {x : Var} {M : Term Var} :
    (Term.var x).EquivAlpha M ↔ M = .var x := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .var x

/-- $\alpha$-equivalence with a variable term on the right holds only for the identical variable. -/
@[simp]
theorem Term.equivAlpha_var_right_iff [DecidableEq Var] {M : Term Var} {x : Var} :
    M.EquivAlpha (.var x) ↔ M = .var x := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .var x

/-- $\alpha$-equivalence on values, lifted from `Term.EquivAlpha`.

As with `Term.EquivAlpha`, the intended semantics requires `[Infinite Var]`; on finite `Var`, any
two $\lambda$-abstraction values are vacuously related via `Term.EquivAlpha.lam`. -/
def Val.EquivAlpha [DecidableEq Var] (V₁ V₂ : Val Var) : Prop :=
  V₁.toTerm.EquivAlpha V₂.toTerm

/-- Unfolding equation for `Val.EquivAlpha`. -/
theorem Val.equivAlpha_def [DecidableEq Var] (V₁ V₂ : Val Var) :
    V₁.EquivAlpha V₂ ↔ V₁.toTerm.EquivAlpha V₂.toTerm := Iff.rfl

/-- Reflexivity of `Val.EquivAlpha`. -/
theorem Val.EquivAlpha.refl [DecidableEq Var] (V : Val Var) : V.EquivAlpha V :=
  Term.EquivAlpha.refl V.toTerm

/-- Symmetry of `Val.EquivAlpha`. -/
theorem Val.EquivAlpha.symm [DecidableEq Var] {V₁ V₂ : Val Var} (h : V₁.EquivAlpha V₂) :
    V₂.EquivAlpha V₁ :=
  Term.EquivAlpha.symm h

/-- Transitivity of `Val.EquivAlpha`. -/
theorem Val.EquivAlpha.trans [DecidableEq Var] {V₁ V₂ V₃ : Val Var}
    (h₁₂ : V₁.EquivAlpha V₂) (h₂₃ : V₂.EquivAlpha V₃) : V₁.EquivAlpha V₃ :=
  Term.EquivAlpha.trans h₁₂ h₂₃

/-- Permutation equivariance of `Val.EquivAlpha`. -/
theorem Val.EquivAlpha.perm [DecidableEq Var] {V₁ V₂ : Val Var} (π : Equiv.Perm Var)
    (h : V₁.EquivAlpha V₂) : (V₁.perm π).EquivAlpha (V₂.perm π) := by
  rw [Val.equivAlpha_def, Val.toTerm_perm, Val.toTerm_perm]
  exact Term.EquivAlpha.perm π h

/-- $\alpha$-equivalent values have identical free variables. -/
theorem Val.EquivAlpha.fv_eq [DecidableEq Var] [Infinite Var] {V₁ V₂ : Val Var}
    (h : V₁.EquivAlpha V₂) : V₁.fv = V₂.fv := by
  rw [← Val.fv_toTerm, ← Val.fv_toTerm]
  exact Term.EquivAlpha.fv_eq h

/-- Permuting a value by a permutation fixing its free variables yields an $\alpha$-equivalent
value. -/
theorem Val.equivAlpha_perm_of_eqOn_fv [DecidableEq Var] (V : Val Var) (π : Equiv.Perm Var)
    (hπ : ∀ x ∈ V.fv, π x = x) : (V.perm π).EquivAlpha V := by
  rw [Val.equivAlpha_def, Val.toTerm_perm]
  exact Term.equivAlpha_perm_of_eqOn_fv V.toTerm π (by simpa using hπ)

/-- Structural $\alpha$-equivalence on evaluation contexts.

As with `Term.EquivAlpha` and `Val.EquivAlpha`, the intended semantics requires `[Infinite Var]`.
-/
inductive EvalCtx.EquivAlpha [DecidableEq Var] : EvalCtx Var → EvalCtx Var → Prop
  | hole : EvalCtx.EquivAlpha .hole .hole
  | appR {V₁ V₂ : Val Var} {E₁ E₂ : EvalCtx Var} :
      V₁.EquivAlpha V₂ → EvalCtx.EquivAlpha E₁ E₂ →
      EvalCtx.EquivAlpha (.appR V₁ E₁) (.appR V₂ E₂)
  | appL {E₁ E₂ : EvalCtx Var} {M₁ M₂ : Term Var} :
      EvalCtx.EquivAlpha E₁ E₂ → M₁.EquivAlpha M₂ →
      EvalCtx.EquivAlpha (.appL E₁ M₁) (.appL E₂ M₂)

/-- Reflexivity of `EvalCtx.EquivAlpha`. -/
theorem EvalCtx.EquivAlpha.refl [DecidableEq Var] (E : EvalCtx Var) : E.EquivAlpha E := by
  induction E with
  | hole => exact .hole
  | appR V E ih => exact .appR (Val.EquivAlpha.refl V) ih
  | appL E M ih => exact .appL ih (Term.EquivAlpha.refl M)

/-- Symmetry of `EvalCtx.EquivAlpha`. -/
theorem EvalCtx.EquivAlpha.symm [DecidableEq Var] {E₁ E₂ : EvalCtx Var}
    (h : E₁.EquivAlpha E₂) : E₂.EquivAlpha E₁ := by
  induction h with
  | hole => exact .hole
  | appR hV _ ih => exact .appR hV.symm ih
  | appL _ hM ih => exact .appL ih hM.symm

/-- Transitivity of `EvalCtx.EquivAlpha`. -/
theorem EvalCtx.EquivAlpha.trans [DecidableEq Var] {E₁ E₂ E₃ : EvalCtx Var}
    (h₁₂ : E₁.EquivAlpha E₂) (h₂₃ : E₂.EquivAlpha E₃) : E₁.EquivAlpha E₃ := by
  induction h₁₂ generalizing E₃ with
  | hole => exact h₂₃
  | appR hV _ ih =>
    cases h₂₃ with
    | appR hV' hE' => exact .appR (hV.trans hV') (ih hE')
  | appL _ hM ih =>
    cases h₂₃ with
    | appL hE' hM' => exact .appL (ih hE') (hM.trans hM')

/-- Permutation equivariance of `EvalCtx.EquivAlpha`. -/
theorem EvalCtx.EquivAlpha.perm [DecidableEq Var] {E₁ E₂ : EvalCtx Var} (π : Equiv.Perm Var)
    (h : E₁.EquivAlpha E₂) : (E₁.perm π).EquivAlpha (E₂.perm π) := by
  induction h with
  | hole => exact .hole
  | appR hV _ ih => exact .appR (hV.perm π) ih
  | appL _ hM ih => exact .appL ih (hM.perm π)

/-- $\alpha$-equivalent evaluation contexts have identical free variables. -/
theorem EvalCtx.EquivAlpha.fv_eq [DecidableEq Var] [Infinite Var] {E₁ E₂ : EvalCtx Var}
    (h : E₁.EquivAlpha E₂) : E₁.fv = E₂.fv := by
  induction h with
  | hole => rfl
  | appR hV _ ih => simp [hV.fv_eq, ih]
  | appL _ hM ih => simp [ih, hM.fv_eq]

/-- Plugging preserves $\alpha$-equivalence. -/
theorem EvalCtx.EquivAlpha.plug [DecidableEq Var] {E₁ E₂ : EvalCtx Var} {M₁ M₂ : Term Var}
    (hE : E₁.EquivAlpha E₂) (hM : M₁.EquivAlpha M₂) :
    (E₁.plug M₁).EquivAlpha (E₂.plug M₂) := by
  induction hE with
  | hole => exact hM
  | appR hV _ ih => exact .app hV ih
  | appL _ hN ih => exact .app ih hN

/-- Permuting an evaluation context by a permutation fixing its free variables yields an
$\alpha$-equivalent context. -/
theorem EvalCtx.equivAlpha_perm_of_eqOn_fv [DecidableEq Var] (E : EvalCtx Var)
    (π : Equiv.Perm Var) (hπ : ∀ x ∈ E.fv, π x = x) : (E.perm π).EquivAlpha E := by
  induction E with
  | hole => exact .hole
  | appR V E ih =>
    simp only [EvalCtx.fv_appR, Finset.mem_union] at hπ
    exact .appR
      (Val.equivAlpha_perm_of_eqOn_fv V π fun x hx => hπ x (.inl hx))
      (ih fun x hx => hπ x (.inr hx))
  | appL E M ih =>
    simp only [EvalCtx.fv_appL, Finset.mem_union] at hπ
    exact .appL
      (ih fun x hx => hπ x (.inl hx))
      (Term.equivAlpha_perm_of_eqOn_fv M π fun x hx => hπ x (.inr hx))

/-- Decomposing a term $\alpha$-equivalent to `E₁.plug M₁`. -/
theorem EvalCtx.equivAlpha_plug_inv [DecidableEq Var] {E₁ : EvalCtx Var} {M₁ M₂ : Term Var}
    (h : (E₁.plug M₁).EquivAlpha M₂) :
    ∃ (E₂ : EvalCtx Var) (M₂' : Term Var),
      M₂ = E₂.plug M₂' ∧ E₁.EquivAlpha E₂ ∧ M₁.EquivAlpha M₂' := by
  induction E₁ generalizing M₂ with
  | hole =>
    exact ⟨.hole, M₂, rfl, .hole, h⟩
  | appR V₁ E₁ ih =>
    simp only [EvalCtx.plug_appR] at h
    cases h with
    | app hV hE =>
      rcases hV.isVal_iff.mp (Term.isVal_toTerm V₁) with ⟨V₂, rfl⟩
      rcases ih hE with ⟨E₂, M₂', rfl, hE₁₂, hM₁₂⟩
      exact ⟨.appR V₂ E₂, M₂', rfl, .appR hV hE₁₂, hM₁₂⟩
  | appL E₁ N₁ ih =>
    simp only [EvalCtx.plug_appL] at h
    cases h with
    | app hE hN =>
      rcases ih hE with ⟨E₂, M₂', rfl, hE₁₂, hM₁₂⟩
      exact ⟨.appL E₂ _, M₂', rfl, .appL hE₁₂ hN, hM₁₂⟩

end LambdaCalculus.CBV

end
