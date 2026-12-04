module

public import PaperLib.Computability.Complexity.AlgebraicTree.Basic

/-!
# Monadic Algebraic Program Builders, Compilation, Register Framing, and Safety

This module defines the compositional monadic builder `AlgProg` for algebraic computation trees,
together with compilation to `AlgCompTree`, operational state-threaded execution, register framing,
structural postconditions, worst-case depth bounds, and path division safety:

- `AlgProg` and `AlgProg.bind`, with universe-polymorphic `Monad` and `LawfulMonad` instances.
- Tree compilation `AlgProg.toTree` and its leaf-grafting composition law `AlgProg.toTree_bind`.
- Operational execution `AlgProg.runAux` and `AlgProg.eval`, bind threading `AlgProg.runAux_bind`,
  and exact agreement with compiled tree evaluation (`AlgProg.evalAux_toTree_eq_runAux`,
  `AlgProg.eval_toTree`).
- Register framing (`AlgProg.le_runAux_reg`, `AlgProg.runAux_env_eq_of_lt`,
  `AlgOperand.eval_runAux_of_validBelow`, `AlgProg.ValidFrom`,
  `AlgProg.ValidFrom.runAux_congr_env`).
- Structural postconditions `AlgProg.AllReturns`, worst-case depth bounds `AlgProg.HasDepthLe`
  (with additive bind composition `AlgProg.HasDepthLe.bind_of_allReturns` and compiled tree bound
  `AlgProg.HasDepthLe.depth_toTree_le`), and path division safety (`AlgProg.HasSafeExecFrom`,
  `AlgProg.HasSafeExec`, `AlgProg.hasSafeExecFrom_toTree_iff`, `AlgProg.hasSafeExecFrom_bind`).

## Main declarations

- `PaperLib.Computability.AlgProg`, `PaperLib.Computability.AlgProg.bind`,
  `PaperLib.Computability.AlgProg.instMonad`, `PaperLib.Computability.AlgProg.instLawfulMonad`:
  monadic algebraic program builder.
- `PaperLib.Computability.AlgProg.toTree`, `PaperLib.Computability.AlgProg.toTree_bind`:
  compilation to `AlgCompTree`.
- `PaperLib.Computability.AlgProg.runAux`, `PaperLib.Computability.AlgProg.eval`,
  `PaperLib.Computability.AlgProg.runAux_bind`,
  `PaperLib.Computability.AlgProg.evalAux_toTree_eq_runAux`: state-threaded operational semantics
  and compiled tree agreement.
- `PaperLib.Computability.AlgProg.ValidFrom`,
  `PaperLib.Computability.AlgProg.ValidFrom.runAux_congr_env`,
  `PaperLib.Computability.AlgProg.le_runAux_reg`,
  `PaperLib.Computability.AlgProg.runAux_env_eq_of_lt`,
  `PaperLib.Computability.AlgOperand.eval_runAux_of_validBelow`: register framing invariants.
- `PaperLib.Computability.AlgProg.AllReturns`, `PaperLib.Computability.AlgProg.HasDepthLe`,
  `PaperLib.Computability.AlgProg.HasSafeExecFrom`,
  `PaperLib.Computability.AlgProg.HasSafeExec`: postconditions, depth bounds, and path division
  safety.

## References

- Peter Bürgisser, Michael Clausen, and M. Amin Shokrollahi, *Algebraic Complexity Theory*,
  Grundlehren der mathematischen Wissenschaften **315**, Springer-Verlag, Berlin, 1997
  (ISBN 978-3-540-60582-9).
-/

public section

namespace PaperLib.Computability

universe u v w w₁ w₂ w₃

/-- Compositional monadic builder for algebraic computation trees over input coordinates `ι` and
scalar field `K`, producing an output of type `α`. -/
inductive AlgProg (ι : Type u) (K : Type v) (α : Type w) : Type (max u v w)
  | ret (a : α) : AlgProg ι K α
  | emit (op : AlgBinOp) (lhs rhs : AlgOperand ι K)
      (cont : AlgOperand ι K → AlgProg ι K α) : AlgProg ι K α
  | branchLt (lhs rhs : AlgOperand ι K)
      (ltBranch geBranch : AlgProg ι K α) : AlgProg ι K α

namespace AlgProg

section MonadCore

/-- Monadic bind on `AlgProg`, grafting continuation programs at every `.ret` leaf. -/
@[expose]
def bind {ι : Type u} {K : Type v} {α : Type w₁} {β : Type w₂} :
    AlgProg ι K α → (α → AlgProg ι K β) → AlgProg ι K β
  | .ret a, f => f a
  | .emit op lhs rhs cont, f => .emit op lhs rhs fun v ↦ (cont v).bind f
  | .branchLt lhs rhs ltBr geBr, f => .branchLt lhs rhs (ltBr.bind f) (geBr.bind f)

/-- Unfolding `bind` at a `.ret` leaf. -/
@[simp, grind =]
lemma bind_ret {ι : Type u} {K : Type v} {α : Type w₁} {β : Type w₂} (a : α)
    (f : α → AlgProg ι K β) : (AlgProg.ret a).bind f = f a := rfl

/-- Unfolding `bind` at an `.emit` node. -/
@[simp, grind =]
lemma bind_emit {ι : Type u} {K : Type v} {α : Type w₁} {β : Type w₂} (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (cont : AlgOperand ι K → AlgProg ι K α)
    (f : α → AlgProg ι K β) :
    (AlgProg.emit op lhs rhs cont).bind f =
      AlgProg.emit op lhs rhs fun v ↦ (cont v).bind f := rfl

/-- Unfolding `bind` at a `.branchLt` node. -/
@[simp, grind =]
lemma bind_branchLt {ι : Type u} {K : Type v} {α : Type w₁} {β : Type w₂}
    (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α) (f : α → AlgProg ι K β) :
    (AlgProg.branchLt lhs rhs ltBr geBr).bind f =
      AlgProg.branchLt lhs rhs (ltBr.bind f) (geBr.bind f) := rfl

/-- Right identity law for `AlgProg.bind`. -/
lemma bind_ret_right {ι : Type u} {K : Type v} {α : Type w} (p : AlgProg ι K α) :
    p.bind AlgProg.ret = p := by
  induction p with
  | ret _ => rfl
  | emit op l r cont ih =>
    rw [bind_emit]
    congr 1
    funext v
    exact ih v
  | branchLt l r t e iht ihe => rw [bind_branchLt, iht, ihe]

/-- Associativity of universe-polymorphic `AlgProg.bind`. -/
lemma bind_assoc {ι : Type u} {K : Type v} {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    (p : AlgProg ι K α) (f : α → AlgProg ι K β) (g : β → AlgProg ι K γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret _ => rfl
  | emit op l r cont ih =>
    simp only [bind_emit]
    congr 1
    funext v
    exact ih v
  | branchLt l r t e iht ihe => rw [bind_branchLt, bind_branchLt, bind_branchLt, iht, ihe]

/-- `Monad` instance for `AlgProg ι K`. -/
instance instMonad {ι : Type u} {K : Type v} : Monad (AlgProg.{u, v, w} ι K) where
  pure := AlgProg.ret
  bind := AlgProg.bind

/-- `LawfulMonad` instance for `AlgProg ι K`. -/
@[expose]
instance instLawfulMonad {ι : Type u} {K : Type v} :
    LawfulMonad (AlgProg.{u, v, w} ι K) :=
  LawfulMonad.mk'
    (id_map := fun p ↦ p.bind_ret_right)
    (pure_bind := fun _ _ ↦ rfl)
    (bind_assoc := fun p f g ↦ p.bind_assoc f g)

/-- Rewrites `pure` on `AlgProg` to `AlgProg.ret`. -/
@[simp]
lemma pure_eq_ret {ι : Type u} {K : Type v} {α : Type w} (a : α) :
    (pure a : AlgProg ι K α) = AlgProg.ret a := rfl

/-- Rewrites `>>=` on `AlgProg` to `AlgProg.bind`. -/
@[simp]
lemma bind_eq {ι : Type u} {K : Type v} {α β : Type w} (p : AlgProg ι K α)
    (f : α → AlgProg ι K β) : (p >>= f) = p.bind f := rfl

end MonadCore

section Compile

/-- Compiles an `AlgProg` into a concrete `AlgCompTree`, allocating fresh registers starting at
`k`. -/
@[expose]
def toTree {ι K R : Type*} (k : ℕ) : AlgProg ι K R → AlgCompTree ι K R
  | .ret a => .ret a
  | .emit op lhs rhs cont => .comp op lhs rhs ((cont (.var k)).toTree (k + 1))
  | .branchLt lhs rhs ltBr geBr => .branchLt lhs rhs (ltBr.toTree k) (geBr.toTree k)

/-- Compilation of a `.ret` leaf. -/
@[simp, grind =]
lemma toTree_ret {ι K R : Type*} (k : ℕ) (a : R) :
    (AlgProg.ret a : AlgProg ι K R).toTree k = .ret a := rfl

/-- Compilation of an `.emit` node. -/
@[simp, grind =]
lemma toTree_emit {ι K R : Type*} (k : ℕ) (op : AlgBinOp) (lhs rhs : AlgOperand ι K)
    (cont : AlgOperand ι K → AlgProg ι K R) :
    (AlgProg.emit op lhs rhs cont).toTree k =
      .comp op lhs rhs ((cont (.var k)).toTree (k + 1)) := rfl

/-- Compilation of a `.branchLt` node. -/
@[simp, grind =]
lemma toTree_branchLt {ι K R : Type*} (k : ℕ) (lhs rhs : AlgOperand ι K)
    (ltBr geBr : AlgProg ι K R) :
    (AlgProg.branchLt lhs rhs ltBr geBr).toTree k =
      .branchLt lhs rhs (ltBr.toTree k) (geBr.toTree k) := rfl

/-- Compiling `p.bind f` from counter `k` agrees with grafting `(f a).toTree k'` onto the leaves
of `p.toTree k`. -/
lemma toTree_bind {ι K α β : Type*} (k : ℕ) (p : AlgProg ι K α) (f : α → AlgProg ι K β) :
    (p.bind f).toTree k = (p.toTree k).bindFrom k (fun k' a ↦ (f a).toTree k') := by
  induction p generalizing k with
  | ret _ => rfl
  | emit op lhs rhs cont ih =>
    simp only [bind_emit, toTree_emit, AlgCompTree.bindFrom_comp, ih (.var k) (k + 1)]
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    simp only [bind_branchLt, toTree_branchLt, AlgCompTree.bindFrom_branchLt, ihLt k, ihGe k]

end Compile

section RunAux

variable {ι K α : Type*} [Field K] [LinearOrder K]

/-- Operational execution of an `AlgProg`, returning `(output, nextReg, updatedEnv)`. -/
@[expose]
def runAux (x : ι → K) (k : ℕ) (env : ℕ → K) : AlgProg ι K α → α × ℕ × (ℕ → K)
  | .ret a => (a, k, env)
  | .emit op lhs rhs cont =>
      (cont (.var k)).runAux x (k + 1)
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
  | .branchLt lhs rhs ltBr geBr =>
      if lhs.eval x env < rhs.eval x env then ltBr.runAux x k env else geBr.runAux x k env

/-- Execution of a `.ret` node. -/
@[simp, grind =]
lemma runAux_ret (x : ι → K) (k : ℕ) (env : ℕ → K) (a : α) :
    (AlgProg.ret a : AlgProg ι K α).runAux x k env = (a, k, env) := rfl

/-- Execution of an `.emit` node. -/
@[simp, grind =]
lemma runAux_emit (x : ι → K) (k : ℕ) (env : ℕ → K) (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (cont : AlgOperand ι K → AlgProg ι K α) :
    (AlgProg.emit op lhs rhs cont).runAux x k env =
      (cont (.var k)).runAux x (k + 1)
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := rfl

/-- Execution of a `.branchLt` node. -/
@[simp, grind =]
lemma runAux_branchLt (x : ι → K) (k : ℕ) (env : ℕ → K) (lhs rhs : AlgOperand ι K)
    (ltBr geBr : AlgProg ι K α) :
    (AlgProg.branchLt lhs rhs ltBr geBr).runAux x k env =
      if lhs.eval x env < rhs.eval x env then ltBr.runAux x k env else geBr.runAux x k env := rfl

/-- Root output of an `AlgProg` executed from counter `0` and the zero environment. -/
@[expose]
def eval (p : AlgProg ι K α) (x : ι → K) : α :=
  (p.runAux x 0 (fun _ ↦ 0)).1

/-- Definitional equality for `AlgProg.eval`. -/
lemma eval_def :
    (eval : AlgProg ι K α → (ι → K) → α) = fun p x ↦ (p.runAux x 0 (fun _ ↦ 0)).1 := rfl

/-- Unfolding formula for `AlgProg.eval`. -/
@[grind =]
lemma eval_apply (p : AlgProg ι K α) (x : ι → K) :
    p.eval x = (p.runAux x 0 (fun _ ↦ 0)).1 := rfl

/-- Root evaluation of a `.ret` node. -/
@[simp, grind =]
lemma eval_ret (a : α) (x : ι → K) : (AlgProg.ret a : AlgProg ι K α).eval x = a := rfl

/-- Operational execution threads the state through `AlgProg.bind`. -/
lemma runAux_bind {β : Type*} (p : AlgProg ι K α) (f : α → AlgProg ι K β) (x : ι → K)
    (k : ℕ) (env : ℕ → K) :
    (p.bind f).runAux x k env =
      let r := p.runAux x k env
      (f r.1).runAux x r.2.1 r.2.2 := by
  induction p generalizing k env with
  | ret _ => rfl
  | emit op lhs rhs cont ih =>
    simp only [bind_emit, runAux_emit]
    exact ih (.var k) (k + 1) _
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    simp only [bind_branchLt, runAux_branchLt]
    split_ifs <;> [exact ihLt k env; exact ihGe k env]

/-- Compiled tree evaluation agrees with `AlgProg.runAux` output. -/
lemma evalAux_toTree_eq_runAux (p : AlgProg ι K α) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (p.toTree k).evalAux k x env = (p.runAux x k env).1 := by
  induction p generalizing k env with
  | ret _ => rfl
  | emit op lhs rhs cont ih =>
    simp only [toTree_emit, AlgCompTree.evalAux_comp, runAux_emit]
    exact ih (.var k) (k + 1) _
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    simp only [toTree_branchLt, AlgCompTree.evalAux_branchLt, runAux_branchLt]
    split_ifs <;> [exact ihLt k env; exact ihGe k env]

/-- Root evaluation of the compiled computation tree agrees with `AlgProg.eval`. -/
@[simp, grind =]
lemma eval_toTree (p : AlgProg ι K α) (x : ι → K) : (p.toTree 0).eval x = p.eval x :=
  p.evalAux_toTree_eq_runAux 0 x (fun _ ↦ 0)

/-- Execution never decreases the fresh-register counter `k`. -/
lemma le_runAux_reg (p : AlgProg ι K α) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    k ≤ (p.runAux x k env).2.1 := by
  induction p generalizing k env with
  | ret _ => exact le_rfl
  | emit op lhs rhs cont ih =>
    exact Nat.le_of_succ_le (ih (.var k) (k + 1) _)
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    rw [runAux_branchLt]
    split_ifs <;> [exact ihLt k env; exact ihGe k env]

/-- Execution leaves every register strictly below `k` unmodified. -/
lemma runAux_env_eq_of_lt (p : AlgProg ι K α) (x : ι → K) (k : ℕ) (env : ℕ → K)
    {j : ℕ} (hj : j < k) : (p.runAux x k env).2.2 j = env j := by
  induction p generalizing k env with
  | ret _ => rfl
  | emit op lhs rhs cont ih =>
    rw [runAux_emit, ih (.var k) (k + 1) _ (Nat.lt_succ_of_lt hj)]
    exact Function.update_of_ne (Nat.ne_of_lt hj) _ env
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    rw [runAux_branchLt]
    split_ifs <;> [exact ihLt k env hj; exact ihGe k env hj]

end RunAux

section ValidFrom

variable {ι K α : Type*}

/-- Predicate asserting that every operand read by `p` refers only to registers allocated prior to
its use, starting from register counter `k`. -/
@[expose]
def ValidFrom (k : ℕ) : AlgProg ι K α → Prop
  | .ret _ => True
  | .emit _ lhs rhs cont =>
      lhs.ValidBelow k ∧ rhs.ValidBelow k ∧ (cont (.var k)).ValidFrom (k + 1)
  | .branchLt lhs rhs ltBr geBr =>
      lhs.ValidBelow k ∧ rhs.ValidBelow k ∧ ltBr.ValidFrom k ∧ geBr.ValidFrom k

/-- A `.ret` leaf is valid from any register bound. -/
@[simp, grind =]
lemma validFrom_ret (k : ℕ) (a : α) :
    (AlgProg.ret a : AlgProg ι K α).ValidFrom k ↔ True := Iff.rfl

/-- Register validity of an `.emit` node. -/
@[simp, grind =]
lemma validFrom_emit (k : ℕ) (op : AlgBinOp) (lhs rhs : AlgOperand ι K)
    (cont : AlgOperand ι K → AlgProg ι K α) :
    (AlgProg.emit op lhs rhs cont).ValidFrom k ↔
      lhs.ValidBelow k ∧ rhs.ValidBelow k ∧ (cont (.var k)).ValidFrom (k + 1) := Iff.rfl

/-- Register validity of a `.branchLt` node. -/
@[simp, grind =]
lemma validFrom_branchLt (k : ℕ) (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α) :
    (AlgProg.branchLt lhs rhs ltBr geBr).ValidFrom k ↔
      lhs.ValidBelow k ∧ rhs.ValidBelow k ∧ ltBr.ValidFrom k ∧ geBr.ValidFrom k := Iff.rfl

/-- If `p` is valid from `k`, then running `p` under two environments agreeing below `k` yields the
same output, the same final register counter `k'`, and environments agreeing below `k'`. -/
lemma ValidFrom.runAux_congr_env [Field K] [LinearOrder K] {k : ℕ} {p : AlgProg ι K α}
    (hp : p.ValidFrom k) (x : ι → K) {env₁ env₂ : ℕ → K}
    (henv : ∀ j < k, env₁ j = env₂ j) :
    (p.runAux x k env₁).1 = (p.runAux x k env₂).1 ∧
      (p.runAux x k env₁).2.1 = (p.runAux x k env₂).2.1 ∧
      ∀ j < (p.runAux x k env₁).2.1, (p.runAux x k env₁).2.2 j = (p.runAux x k env₂).2.2 j := by
  induction p generalizing k env₁ env₂ with
  | ret a => exact ⟨rfl, rfl, fun j hj ↦ henv j hj⟩
  | emit op lhs rhs cont ih =>
    obtain ⟨hl, hr, hc⟩ := hp
    have hl' : lhs.eval x env₁ = lhs.eval x env₂ := AlgOperand.eval_congr_env hl henv
    have hr' : rhs.eval x env₁ = rhs.eval x env₂ := AlgOperand.eval_congr_env hr henv
    refine ih (.var k) hc fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [hl', hr']
    · simp [Function.update_of_ne hjk, henv j (by omega)]
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    obtain ⟨hl, hr, hlt, hge⟩ := hp
    have hl' : lhs.eval x env₁ = lhs.eval x env₂ := AlgOperand.eval_congr_env hl henv
    have hr' : rhs.eval x env₁ = rhs.eval x env₂ := AlgOperand.eval_congr_env hr henv
    simp only [runAux_branchLt, hl', hr']
    split_ifs
    · exact ihLt hlt henv
    · exact ihGe hge henv

end ValidFrom

section AllReturnsAndDepth

variable {ι K α : Type*}

/-- Structural postcondition asserting that every `.ret a` leaf of `p` satisfies `Q a`. -/
@[expose]
def AllReturns (p : AlgProg ι K α) (Q : α → Prop) : Prop :=
  match p with
  | .ret a => Q a
  | .emit _ _ _ cont => ∀ v, (cont v).AllReturns Q
  | .branchLt _ _ ltBr geBr => ltBr.AllReturns Q ∧ geBr.AllReturns Q

/-- Leaf characterization of `AllReturns`. -/
@[simp, grind =]
lemma allReturns_ret (a : α) (Q : α → Prop) :
    (AlgProg.ret a : AlgProg ι K α).AllReturns Q ↔ Q a := Iff.rfl

/-- Emission-node characterization of `AllReturns`. -/
@[simp, grind =]
lemma allReturns_emit (op : AlgBinOp) (lhs rhs : AlgOperand ι K)
    (cont : AlgOperand ι K → AlgProg ι K α) (Q : α → Prop) :
    (AlgProg.emit op lhs rhs cont).AllReturns Q ↔ ∀ v, (cont v).AllReturns Q := Iff.rfl

/-- Branch-node characterization of `AllReturns`. -/
@[simp, grind =]
lemma allReturns_branchLt (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α)
    (Q : α → Prop) :
    (AlgProg.branchLt lhs rhs ltBr geBr).AllReturns Q ↔
      ltBr.AllReturns Q ∧ geBr.AllReturns Q := Iff.rfl

/-- Monotonicity of `AllReturns` in the postcondition `Q`. -/
lemma AllReturns.mono {p : AlgProg ι K α} {Q R : α → Prop} (hQR : ∀ a, Q a → R a)
    (hQ : p.AllReturns Q) : p.AllReturns R := by
  induction p with
  | ret a => exact hQR a hQ
  | emit _ _ _ _ ih => exact fun v ↦ ih v (hQ v)
  | branchLt _ _ _ _ ihLt ihGe => exact ⟨ihLt hQ.1, ihGe hQ.2⟩

/-- Every program satisfies the trivial postcondition `fun _ ↦ True`. -/
lemma allReturns_true (p : AlgProg ι K α) : p.AllReturns (fun _ ↦ True) := by
  induction p with
  | ret _ => trivial
  | emit _ _ _ _ ih => exact ih
  | branchLt _ _ _ _ ihLt ihGe => exact ⟨ihLt, ihGe⟩

/-- Composition law for `AllReturns` under `AlgProg.bind`. -/
lemma AllReturns.bind {β : Type*} {p : AlgProg ι K α} {f : α → AlgProg ι K β}
    {Q : α → Prop} {R : β → Prop} (hp : p.AllReturns Q)
    (hf : ∀ a, Q a → (f a).AllReturns R) : (p.bind f).AllReturns R := by
  induction p with
  | ret a => exact hf a hp
  | emit _ _ _ _ ih => exact fun v ↦ ih v (hp v)
  | branchLt _ _ _ _ ihLt ihGe => exact ⟨ihLt hp.1, ihGe hp.2⟩

/-- Every execution of `p` returns an output satisfying any `AllReturns` invariant on `p`. -/
lemma AllReturns.runAux [Field K] [LinearOrder K] {p : AlgProg ι K α} {Q : α → Prop}
    (hp : p.AllReturns Q) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    Q (p.runAux x k env).1 := by
  induction p generalizing k env with
  | ret _ => exact hp
  | emit _ _ _ _ ih => exact ih (.var k) (hp (.var k)) (k + 1) _
  | branchLt _ _ _ _ ihLt ihGe =>
    rw [runAux_branchLt]
    split_ifs <;> [exact ihLt hp.1 k env; exact ihGe hp.2 k env]

/-- Worst-case tree depth bound `p.HasDepthLe d`, independent of the starting register counter. -/
@[expose]
def HasDepthLe (p : AlgProg ι K α) (d : ℕ) : Prop :=
  match p with
  | .ret _ => True
  | .emit _ _ _ cont => 1 ≤ d ∧ ∀ v, (cont v).HasDepthLe (d - 1)
  | .branchLt _ _ ltBr geBr => 1 ≤ d ∧ ltBr.HasDepthLe (d - 1) ∧ geBr.HasDepthLe (d - 1)

/-- Every `.ret` leaf has depth at most `d`. -/
@[simp, grind =]
lemma hasDepthLe_ret (a : α) (d : ℕ) :
    (AlgProg.ret a : AlgProg ι K α).HasDepthLe d ↔ True := Iff.rfl

/-- Depth bound at an `.emit` node. -/
@[simp, grind =]
lemma hasDepthLe_emit (op : AlgBinOp) (lhs rhs : AlgOperand ι K)
    (cont : AlgOperand ι K → AlgProg ι K α) (d : ℕ) :
    (AlgProg.emit op lhs rhs cont).HasDepthLe d ↔
      1 ≤ d ∧ ∀ v, (cont v).HasDepthLe (d - 1) := Iff.rfl

/-- Depth bound at a `.branchLt` node. -/
@[simp, grind =]
lemma hasDepthLe_branchLt (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α) (d : ℕ) :
    (AlgProg.branchLt lhs rhs ltBr geBr).HasDepthLe d ↔
      1 ≤ d ∧ ltBr.HasDepthLe (d - 1) ∧ geBr.HasDepthLe (d - 1) := Iff.rfl

/-- `HasDepthLe` is monotone in the bound `d`. -/
lemma HasDepthLe.mono {p : AlgProg ι K α} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (hp : p.HasDepthLe d₁) : p.HasDepthLe d₂ := by
  induction p generalizing d₁ d₂ with
  | ret _ => trivial
  | emit _ _ _ _ ih =>
    exact ⟨hp.1.trans hle, fun v ↦ ih v (Nat.sub_le_sub_right hle 1) (hp.2 v)⟩
  | branchLt _ _ _ _ ihLt ihGe =>
    exact ⟨hp.1.trans hle, ihLt (Nat.sub_le_sub_right hle 1) hp.2.1,
      ihGe (Nat.sub_le_sub_right hle 1) hp.2.2⟩

/-- Any depth bound on `p` bounds `(p.toTree k).depth` for every starting counter `k`. -/
lemma HasDepthLe.depth_toTree_le {p : AlgProg ι K α} {d : ℕ} (hp : p.HasDepthLe d) (k : ℕ) :
    (p.toTree k).depth ≤ d := by
  induction p generalizing k d with
  | ret _ => simp
  | emit _ _ _ cont ih =>
    have hd : 1 ≤ d := hp.1
    have hc := ih (.var k) (hp.2 (.var k)) (k + 1)
    rw [toTree_emit, AlgCompTree.depth_comp]
    omega
  | branchLt _ _ _ _ ihLt ihGe =>
    have hd : 1 ≤ d := hp.1
    have hl := ihLt hp.2.1 k
    have hr := ihGe hp.2.2 k
    rw [toTree_branchLt, AlgCompTree.depth_branchLt]
    omega

/-- Additive depth composition for `p.bind f` restricted to outputs satisfying an `AllReturns`
postcondition `Q` on `p`. -/
lemma HasDepthLe.bind_of_allReturns {β : Type*} {p : AlgProg ι K α}
    {f : α → AlgProg ι K β} {Q : α → Prop} {d₁ d₂ : ℕ}
    (hp : p.HasDepthLe d₁) (hQ : p.AllReturns Q)
    (hf : ∀ a, Q a → (f a).HasDepthLe d₂) :
    (p.bind f).HasDepthLe (d₁ + d₂) := by
  induction p generalizing d₁ with
  | ret a => exact (hf a hQ).mono (Nat.le_add_left d₂ d₁)
  | emit _ _ _ _ ih =>
    have hd₁ : 1 ≤ d₁ := hp.1
    refine ⟨le_trans hd₁ (Nat.le_add_right d₁ d₂), fun v ↦ ?_⟩
    have hsub : d₁ - 1 + d₂ = d₁ + d₂ - 1 := by omega
    rw [← hsub]
    exact ih v (hp.2 v) (hQ v)
  | branchLt _ _ _ _ ihLt ihGe =>
    have hd₁ : 1 ≤ d₁ := hp.1
    refine ⟨le_trans hd₁ (Nat.le_add_right d₁ d₂), ?_, ?_⟩
    · have hsub : d₁ - 1 + d₂ = d₁ + d₂ - 1 := by omega
      rw [← hsub]
      exact ihLt hp.2.1 hQ.1
    · have hsub : d₁ - 1 + d₂ = d₁ + d₂ - 1 := by omega
      rw [← hsub]
      exact ihGe hp.2.2 hQ.2

/-- Unconditional additive depth composition for `p.bind f`. -/
lemma HasDepthLe.bind {β : Type*} {p : AlgProg ι K α} {f : α → AlgProg ι K β} {d₁ d₂ : ℕ}
    (hp : p.HasDepthLe d₁) (hf : ∀ a, (f a).HasDepthLe d₂) :
    (p.bind f).HasDepthLe (d₁ + d₂) :=
  hp.bind_of_allReturns p.allReturns_true fun a _ ↦ hf a

end AllReturnsAndDepth

section Safety

variable {ι K α : Type*} [Field K] [LinearOrder K]

/-- Path division-safety predicate for `AlgProg` starting at `(k, x, env)`. -/
@[expose]
def HasSafeExecFrom (k : ℕ) (x : ι → K) (env : ℕ → K) : AlgProg ι K α → Prop
  | .ret _ => True
  | .emit op lhs rhs cont =>
      (op = .div → rhs.eval x env ≠ 0) ∧
        (cont (.var k)).HasSafeExecFrom (k + 1) x
          (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
  | .branchLt lhs rhs ltBr geBr =>
      if lhs.eval x env < rhs.eval x env then ltBr.HasSafeExecFrom k x env
      else geBr.HasSafeExecFrom k x env

/-- Every `.ret` leaf is division-safe. -/
@[simp, grind =]
lemma hasSafeExecFrom_ret (k : ℕ) (x : ι → K) (env : ℕ → K) (a : α) :
    (AlgProg.ret a : AlgProg ι K α).HasSafeExecFrom k x env ↔ True := Iff.rfl

/-- Division safety at an `.emit` node. -/
@[simp, grind =]
lemma hasSafeExecFrom_emit (k : ℕ) (x : ι → K) (env : ℕ → K) (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (cont : AlgOperand ι K → AlgProg ι K α) :
    (AlgProg.emit op lhs rhs cont).HasSafeExecFrom k x env ↔
      (op = .div → rhs.eval x env ≠ 0) ∧
        (cont (.var k)).HasSafeExecFrom (k + 1) x
          (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := Iff.rfl

/-- Division safety at a `.branchLt` node. -/
@[simp, grind =]
lemma hasSafeExecFrom_branchLt (k : ℕ) (x : ι → K) (env : ℕ → K) (lhs rhs : AlgOperand ι K)
    (ltBr geBr : AlgProg ι K α) :
    (AlgProg.branchLt lhs rhs ltBr geBr).HasSafeExecFrom k x env ↔
      if lhs.eval x env < rhs.eval x env then ltBr.HasSafeExecFrom k x env
      else geBr.HasSafeExecFrom k x env := Iff.rfl

/-- Root division safety of an `AlgProg` on input `x`. -/
@[expose]
def HasSafeExec (p : AlgProg ι K α) (x : ι → K) : Prop :=
  p.HasSafeExecFrom 0 x (fun _ ↦ 0)

/-- Definitional characterization of `AlgProg.HasSafeExec`. -/
lemma hasSafeExec_def (p : AlgProg ι K α) (x : ι → K) :
    p.HasSafeExec x ↔ p.HasSafeExecFrom 0 x (fun _ ↦ 0) := Iff.rfl

/-- Unfolding characterization of `AlgProg.HasSafeExec`. -/
@[grind =]
lemma hasSafeExec_iff {p : AlgProg ι K α} {x : ι → K} :
    p.HasSafeExec x ↔ p.HasSafeExecFrom 0 x (fun _ ↦ 0) := Iff.rfl

/-- Compiled tree division safety agrees identically with `HasSafeExecFrom`. -/
lemma hasSafeExecFrom_toTree_iff (p : AlgProg ι K α) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (p.toTree k).IsSafeOnAux k x env ↔ p.HasSafeExecFrom k x env := by
  induction p generalizing k env with
  | ret _ => rfl
  | emit op lhs rhs cont ih =>
    simp only [toTree_emit, AlgCompTree.isSafeOnAux_comp, hasSafeExecFrom_emit]
    exact and_congr_right fun _ ↦ ih (.var k) (k + 1) _
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    simp only [toTree_branchLt, AlgCompTree.isSafeOnAux_branchLt, hasSafeExecFrom_branchLt]
    split_ifs <;> [exact ihLt k env; exact ihGe k env]

/-- Root compiled tree division safety agrees with `AlgProg.HasSafeExec`. -/
@[simp, grind =]
lemma hasSafeExec_toTree_iff (p : AlgProg ι K α) (x : ι → K) :
    (p.toTree 0).IsSafeOn x ↔ p.HasSafeExec x :=
  p.hasSafeExecFrom_toTree_iff 0 x (fun _ ↦ 0)

/-- Exact characterization of division safety for `p.bind f`. -/
lemma hasSafeExecFrom_bind {β : Type*} (p : AlgProg ι K α) (f : α → AlgProg ι K β)
    (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (p.bind f).HasSafeExecFrom k x env ↔
      p.HasSafeExecFrom k x env ∧
        (f (p.runAux x k env).1).HasSafeExecFrom
          (p.runAux x k env).2.1 x (p.runAux x k env).2.2 := by
  induction p generalizing k env with
  | ret a => simp
  | emit op lhs rhs cont ih =>
    simp only [bind_emit, hasSafeExecFrom_emit, runAux_emit, ih (.var k) (k + 1) _, and_assoc]
  | branchLt lhs rhs ltBr geBr ihLt ihGe =>
    simp only [bind_branchLt, hasSafeExecFrom_branchLt, runAux_branchLt]
    split_ifs <;> [exact ihLt k env; exact ihGe k env]

end Safety

end AlgProg

section OperandFraming

variable {ι K α : Type*} [Field K] [LinearOrder K]

/-- An operand valid below `k` retains its value across execution from `(k, env)`. -/
lemma AlgOperand.eval_runAux_of_validBelow {o : AlgOperand ι K} {k : ℕ}
    (ho : o.ValidBelow k) (p : AlgProg ι K α) (x : ι → K) (env : ℕ → K) :
    o.eval x (p.runAux x k env).2.2 = o.eval x env :=
  AlgOperand.eval_congr_env ho fun _ hj ↦ p.runAux_env_eq_of_lt x k env hj

end OperandFraming

end PaperLib.Computability
