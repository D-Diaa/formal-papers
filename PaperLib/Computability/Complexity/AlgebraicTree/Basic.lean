module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card

/-!
# Algebraic Computation Trees, Division Safety, and Coordinate Sensitivity

This module develops the foundational model of algebraic computation trees over a field or linearly
ordered field `K` and input coordinate type `ι`:

- Binary field operations (`AlgBinOp`) and field evaluation (`AlgBinOp.apply`).
- Operands (`AlgOperand`) representing scalar constants (`const`), input coordinates (`input`), and
  computed registers (`var`), together with evaluation (`AlgOperand.eval`), register validity below
  `k` (`AlgOperand.ValidBelow`), and input coordinate support (`AlgOperand.reads`).
- Algebraic computation trees (`AlgCompTree`) with worst-case depth (`AlgCompTree.depth`),
  operational evaluation (`AlgCompTree.evalAux`, `AlgCompTree.eval`), executed path step counts
  (`AlgCompTree.stepsAux`, `AlgCompTree.steps`), path division safety (`AlgCompTree.IsSafeOnAux`,
  `AlgCompTree.IsSafeOn`), executed coordinate sets (`AlgCompTree.readCoordsAux`,
  `AlgCompTree.readCoords`), leaf-grafting (`AlgCompTree.bindFrom`), path-perturbation invariance,
  and single-coordinate sensitivity adversary lower bounds
  (`AlgCompTree.card_le_two_mul_steps_of_single_coord_sensitive`,
  `AlgCompTree.fin_le_two_mul_steps_of_single_coord_sensitive`).

## Main declarations

- `PaperLib.Computability.AlgBinOp`, `PaperLib.Computability.AlgBinOp.apply`: binary field
  operations.
- `PaperLib.Computability.AlgOperand`, `PaperLib.Computability.AlgOperand.eval`,
  `PaperLib.Computability.AlgOperand.ValidBelow`, `PaperLib.Computability.AlgOperand.reads`:
  operand AST, semantics, register validity, and input coordinate support.
- `PaperLib.Computability.AlgCompTree`, `PaperLib.Computability.AlgCompTree.depth`,
  `PaperLib.Computability.AlgCompTree.evalAux`, `PaperLib.Computability.AlgCompTree.eval`,
  `PaperLib.Computability.AlgCompTree.stepsAux`, `PaperLib.Computability.AlgCompTree.steps`,
  `PaperLib.Computability.AlgCompTree.IsSafeOnAux`,
  `PaperLib.Computability.AlgCompTree.IsSafeOn`,
  `PaperLib.Computability.AlgCompTree.readCoordsAux`,
  `PaperLib.Computability.AlgCompTree.readCoords`,
  `PaperLib.Computability.AlgCompTree.bindFrom`: algebraic computation trees and operational
  invariants.
- `PaperLib.Computability.AlgCompTree.card_le_two_mul_steps_of_single_coord_sensitive`,
  `PaperLib.Computability.AlgCompTree.card_le_two_mul_depth_of_single_coord_sensitive`,
  `PaperLib.Computability.AlgCompTree.fin_le_two_mul_steps_of_single_coord_sensitive`,
  `PaperLib.Computability.AlgCompTree.fin_le_two_mul_depth_of_single_coord_sensitive`: adversary
  lower bounds from single-coordinate sensitivity.

## References

- Peter Bürgisser, Michael Clausen, and M. Amin Shokrollahi, *Algebraic Complexity Theory*,
  Grundlehren der mathematischen Wissenschaften **315**, Springer-Verlag, Berlin, 1997
  (ISBN 978-3-540-60582-9).
- J. Michael Steele and Andrew C. Yao, *Lower bounds for algebraic decision trees*, Journal of
  Algorithms **3** (1982), no. 1, 1–8 (DOI: 10.1016/0196-6774(82)90002-5).
- Michael O. Rabin, *Proving simultaneous positivity of linear forms*, Journal of Computer and
  System Sciences **6** (1972), no. 6, 639–650 (DOI: 10.1016/s0022-0000(72)80034-5).
-/

public section

namespace PaperLib.Computability

section Operands

/-- Binary arithmetic operations available at computation nodes of an algebraic tree: addition,
subtraction, multiplication, and division. -/
inductive AlgBinOp : Type
  | add
  | sub
  | mul
  | div
  deriving DecidableEq

namespace AlgBinOp

/-- Field evaluation of an `AlgBinOp` on two scalars `a, b : K`. Over a field, division by `0`
follows Mathlib's totalized default `a / 0 = 0`; division safety is tracked separately by
`AlgCompTree.IsSafeOn`. -/
@[expose]
def apply {K : Type*} [Field K] : AlgBinOp → K → K → K
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b

/-- Definitional equality for `AlgBinOp.apply`. -/
lemma apply_def {K : Type*} [Field K] (op : AlgBinOp) (a b : K) :
    op.apply a b = match op with
      | .add => a + b
      | .sub => a - b
      | .mul => a * b
      | .div => a / b := by
  cases op <;> rfl

/-- Applying `.add` evaluates to `a + b`. -/
@[simp, grind =]
lemma apply_add {K : Type*} [Field K] (a b : K) : AlgBinOp.add.apply a b = a + b := rfl

/-- Applying `.sub` evaluates to `a - b`. -/
@[simp, grind =]
lemma apply_sub {K : Type*} [Field K] (a b : K) : AlgBinOp.sub.apply a b = a - b := rfl

/-- Applying `.mul` evaluates to `a * b`. -/
@[simp, grind =]
lemma apply_mul {K : Type*} [Field K] (a b : K) : AlgBinOp.mul.apply a b = a * b := rfl

/-- Applying `.div` evaluates to `a / b`. -/
@[simp, grind =]
lemma apply_div {K : Type*} [Field K] (a b : K) : AlgBinOp.div.apply a b = a / b := rfl

end AlgBinOp

/-- An operand in an algebraic computation tree or program over input coordinates `ι` and scalar
field `K`: a scalar constant `const c`, an input coordinate `input i`, or a computed register
`var id`. -/
inductive AlgOperand (ι : Type*) (K : Type*)
  | const (c : K)
  | input (i : ι)
  | var (id : ℕ)
  deriving DecidableEq

namespace AlgOperand

section EvalAndValidity

variable {ι K : Type*}

/-- Evaluates an `AlgOperand` relative to an input vector `x : ι → K` and a register environment
`env : ℕ → K`. -/
@[expose]
def eval (x : ι → K) (env : ℕ → K) : AlgOperand ι K → K
  | .const c => c
  | .input i => x i
  | .var id => env id

/-- Definitional equality for `AlgOperand.eval`. -/
lemma eval_def (x : ι → K) (env : ℕ → K) :
    eval x env = fun o ↦ match o with
      | .const c => c
      | .input i => x i
      | .var id => env id := by
  ext o
  cases o <;> rfl

/-- Evaluation of a constant operand. -/
@[simp, grind =]
lemma eval_const (x : ι → K) (env : ℕ → K) (c : K) :
    (AlgOperand.const c : AlgOperand ι K).eval x env = c := rfl

/-- Evaluation of an input-coordinate operand. -/
@[simp, grind =]
lemma eval_input (x : ι → K) (env : ℕ → K) (i : ι) :
    (AlgOperand.input i : AlgOperand ι K).eval x env = x i := rfl

/-- Evaluation of a register variable operand. -/
@[simp, grind =]
lemma eval_var (x : ι → K) (env : ℕ → K) (id : ℕ) :
    (AlgOperand.var id : AlgOperand ι K).eval x env = env id := rfl

/-- Predicate asserting that every register index referenced by an `AlgOperand` is strictly below
`k`. -/
@[expose]
def ValidBelow (k : ℕ) : AlgOperand ι K → Prop
  | .const _ => True
  | .input _ => True
  | .var id => id < k

/-- Definitional characterization of `AlgOperand.ValidBelow`. -/
lemma validBelow_def (k : ℕ) (o : AlgOperand ι K) :
    o.ValidBelow k ↔ match o with
      | .const _ => True
      | .input _ => True
      | .var id => id < k := by
  cases o <;> rfl

/-- Every constant operand is valid below any register bound `k`. -/
@[simp, grind =]
lemma validBelow_const (k : ℕ) (c : K) :
    (AlgOperand.const c : AlgOperand ι K).ValidBelow k ↔ True := Iff.rfl

/-- Every input-coordinate operand is valid below any register bound `k`. -/
@[simp, grind =]
lemma validBelow_input (k : ℕ) (i : ι) :
    (AlgOperand.input i : AlgOperand ι K).ValidBelow k ↔ True := Iff.rfl

/-- A register operand `var id` is valid below `k` if and only if `id < k`. -/
@[simp, grind =]
lemma validBelow_var (k id : ℕ) :
    (AlgOperand.var id : AlgOperand ι K).ValidBelow k ↔ id < k := Iff.rfl

/-- Register validity `ValidBelow` is monotone in the register bound `k`. -/
lemma ValidBelow.mono {k₁ k₂ : ℕ} {o : AlgOperand ι K} (hle : k₁ ≤ k₂)
    (ho : o.ValidBelow k₁) : o.ValidBelow k₂ := by
  cases o with
  | const _ | input _ => trivial
  | var id => exact lt_of_lt_of_le ho hle

/-- If an operand is valid below `k` and two register environments agree below `k`, then the
operand evaluates identically under both environments. -/
lemma eval_congr_env {k : ℕ} {o : AlgOperand ι K} (ho : o.ValidBelow k)
    {x : ι → K} {env₁ env₂ : ℕ → K} (henv : ∀ j < k, env₁ j = env₂ j) :
    o.eval x env₁ = o.eval x env₂ := by
  cases o with
  | const _ | input _ => rfl
  | var id => exact henv id ho

/-- Updating register `k` does not alter the value of an operand valid below `k`. -/
lemma eval_update_of_validBelow {k : ℕ} {o : AlgOperand ι K} (ho : o.ValidBelow k)
    (x : ι → K) (env : ℕ → K) (v : K) :
    o.eval x (Function.update env k v) = o.eval x env :=
  eval_congr_env ho fun _ hj ↦ Function.update_of_ne (Nat.ne_of_lt hj) v env

end EvalAndValidity

section Reads

variable {ι K : Type*}

/-- Finite set of input coordinates read by an `AlgOperand` (singleton `{i}` for `input i`, empty
otherwise). -/
@[expose]
def reads : AlgOperand ι K → Finset ι
  | .const _ => ∅
  | .input i => {i}
  | .var _ => ∅

/-- Definitional equality for `AlgOperand.reads`. -/
lemma reads_def :
    (reads : AlgOperand ι K → Finset ι) = fun o ↦ match o with
      | .const _ => ∅
      | .input i => {i}
      | .var _ => ∅ := by
  ext o i
  cases o <;> simp [reads]

/-- Constant operands read no input coordinates. -/
@[simp, grind =]
lemma reads_const (c : K) : (AlgOperand.const c : AlgOperand ι K).reads = ∅ := rfl

/-- Input operands read the single coordinate `{i}`. -/
@[simp, grind =]
lemma reads_input (i : ι) : (AlgOperand.input i : AlgOperand ι K).reads = {i} := rfl

/-- Register operands read no input coordinates directly. -/
@[simp, grind =]
lemma reads_var (id : ℕ) : (AlgOperand.var id : AlgOperand ι K).reads = ∅ := rfl

/-- Every operand reads at most one input coordinate. -/
lemma reads_card_le_one (o : AlgOperand ι K) : o.reads.card ≤ 1 := by
  cases o <;> simp

/-- If two input vectors agree on `o.reads`, then `o` evaluates identically on them. -/
lemma eval_congr_reads {o : AlgOperand ι K} {x₁ x₂ : ι → K} {env : ℕ → K}
    (hx : ∀ i ∈ o.reads, x₁ i = x₂ i) : o.eval x₁ env = o.eval x₂ env := by
  cases o with
  | const _ | var _ => rfl
  | input i => exact hx i (by simp)

end Reads

end AlgOperand

end Operands

section ComputationTree

/-- An algebraic computation tree over input coordinates `ι`, scalar field `K`, and output type
`R`. Computation nodes assign the result of a binary arithmetic operation to the next fresh
register, and comparison nodes branch on `eval lhs < eval rhs`. -/
inductive AlgCompTree (ι K R : Type*)
  | ret (out : R)
  | comp (op : AlgBinOp) (lhs rhs : AlgOperand ι K) (next : AlgCompTree ι K R)
  | branchLt (lhs rhs : AlgOperand ι K) (ltTree geTree : AlgCompTree ι K R)

namespace AlgCompTree

section DepthAndGraft

variable {ι K R : Type*}

/-- Worst-case depth (maximum number of arithmetic or comparison steps along any root-to-leaf path)
of an algebraic computation tree. -/
@[expose]
def depth : AlgCompTree ι K R → ℕ
  | .ret _ => 0
  | .comp _ _ _ next => 1 + next.depth
  | .branchLt _ _ ltTree geTree => 1 + max ltTree.depth geTree.depth

/-- A leaf has depth `0`. -/
@[simp, grind =]
lemma depth_ret (out : R) : (AlgCompTree.ret out : AlgCompTree ι K R).depth = 0 := rfl

/-- Depth of a computation node. -/
@[simp, grind =]
lemma depth_comp (op : AlgBinOp) (lhs rhs : AlgOperand ι K) (next : AlgCompTree ι K R) :
    (AlgCompTree.comp op lhs rhs next).depth = 1 + next.depth := rfl

/-- Depth of a comparison branch node. -/
@[simp, grind =]
lemma depth_branchLt (lhs rhs : AlgOperand ι K) (ltTree geTree : AlgCompTree ι K R) :
    (AlgCompTree.branchLt lhs rhs ltTree geTree).depth =
      1 + max ltTree.depth geTree.depth := rfl

/-- Leaf-grafting on `AlgCompTree`, supplying the active register counter at each leaf. -/
@[expose]
def bindFrom {α β : Type*} (k : ℕ) :
    AlgCompTree ι K α → (ℕ → α → AlgCompTree ι K β) → AlgCompTree ι K β
  | .ret a, f => f k a
  | .comp op lhs rhs next, f => .comp op lhs rhs (next.bindFrom (k + 1) f)
  | .branchLt lhs rhs ltTree geTree, f =>
      .branchLt lhs rhs (ltTree.bindFrom k f) (geTree.bindFrom k f)

/-- Leaf-grafting at `.ret`. -/
@[simp, grind =]
lemma bindFrom_ret {α β : Type*} (k : ℕ) (a : α) (f : ℕ → α → AlgCompTree ι K β) :
    (AlgCompTree.ret a : AlgCompTree ι K α).bindFrom k f = f k a := rfl

/-- Leaf-grafting at `.comp`. -/
@[simp, grind =]
lemma bindFrom_comp {α β : Type*} (k : ℕ) (op : AlgBinOp) (lhs rhs : AlgOperand ι K)
    (next : AlgCompTree ι K α) (f : ℕ → α → AlgCompTree ι K β) :
    (AlgCompTree.comp op lhs rhs next).bindFrom k f =
      .comp op lhs rhs (next.bindFrom (k + 1) f) := rfl

/-- Leaf-grafting at `.branchLt`. -/
@[simp, grind =]
lemma bindFrom_branchLt {α β : Type*} (k : ℕ) (lhs rhs : AlgOperand ι K)
    (ltTree geTree : AlgCompTree ι K α) (f : ℕ → α → AlgCompTree ι K β) :
    (AlgCompTree.branchLt lhs rhs ltTree geTree).bindFrom k f =
      .branchLt lhs rhs (ltTree.bindFrom k f) (geTree.bindFrom k f) := rfl

end DepthAndGraft

section Semantics

variable {ι K R : Type*} [Field K] [LinearOrder K]

/-- Evaluates an `AlgCompTree` starting from register counter `k`, input `x`, and environment
`env`. -/
@[expose]
def evalAux (k : ℕ) (x : ι → K) (env : ℕ → K) : AlgCompTree ι K R → R
  | .ret out => out
  | .comp op lhs rhs next =>
      next.evalAux (k + 1) x
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
  | .branchLt lhs rhs ltTree geTree =>
      if lhs.eval x env < rhs.eval x env then ltTree.evalAux k x env else geTree.evalAux k x env

/-- Evaluation of a leaf node. -/
@[simp, grind =]
lemma evalAux_ret (k : ℕ) (x : ι → K) (env : ℕ → K) (out : R) :
    (AlgCompTree.ret out : AlgCompTree ι K R).evalAux k x env = out := rfl

/-- Evaluation of a computation node. -/
@[simp, grind =]
lemma evalAux_comp (k : ℕ) (x : ι → K) (env : ℕ → K) (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (next : AlgCompTree ι K R) :
    (AlgCompTree.comp op lhs rhs next).evalAux k x env =
      next.evalAux (k + 1) x
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := rfl

/-- Evaluation of a comparison branch node. -/
@[simp, grind =]
lemma evalAux_branchLt (k : ℕ) (x : ι → K) (env : ℕ → K) (lhs rhs : AlgOperand ι K)
    (ltTree geTree : AlgCompTree ι K R) :
    (AlgCompTree.branchLt lhs rhs ltTree geTree).evalAux k x env =
      if lhs.eval x env < rhs.eval x env then ltTree.evalAux k x env
      else geTree.evalAux k x env := rfl

/-- Evaluates an `AlgCompTree` from register counter `0` and the zero environment. -/
@[expose]
def eval (T : AlgCompTree ι K R) (x : ι → K) : R :=
  T.evalAux 0 x (fun _ ↦ 0)

/-- Definitional equality for `AlgCompTree.eval`. -/
lemma eval_def :
    (eval : AlgCompTree ι K R → (ι → K) → R) = fun T x ↦ T.evalAux 0 x (fun _ ↦ 0) := rfl

/-- Unfolding formula for `AlgCompTree.eval`. -/
@[grind =]
lemma eval_apply (T : AlgCompTree ι K R) (x : ι → K) :
    T.eval x = T.evalAux 0 x (fun _ ↦ 0) := rfl

/-- Leaf evaluation at root. -/
@[simp, grind =]
lemma eval_ret (out : R) (x : ι → K) :
    (AlgCompTree.ret out : AlgCompTree ι K R).eval x = out := rfl

/-- Number of `comp` and `branchLt` nodes executed along the path from `(k, x, env)`. -/
@[expose]
def stepsAux (k : ℕ) (x : ι → K) (env : ℕ → K) : AlgCompTree ι K R → ℕ
  | .ret _ => 0
  | .comp op lhs rhs next =>
      1 + next.stepsAux (k + 1) x
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
  | .branchLt lhs rhs ltTree geTree =>
      1 + if lhs.eval x env < rhs.eval x env then ltTree.stepsAux k x env
        else geTree.stepsAux k x env

/-- Step count of a leaf node. -/
@[simp, grind =]
lemma stepsAux_ret (k : ℕ) (x : ι → K) (env : ℕ → K) (out : R) :
    (AlgCompTree.ret out : AlgCompTree ι K R).stepsAux k x env = 0 := rfl

/-- Step count of a computation node. -/
@[simp, grind =]
lemma stepsAux_comp (k : ℕ) (x : ι → K) (env : ℕ → K) (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (next : AlgCompTree ι K R) :
    (AlgCompTree.comp op lhs rhs next).stepsAux k x env =
      1 + next.stepsAux (k + 1) x
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := rfl

/-- Step count of a comparison branch node. -/
@[simp, grind =]
lemma stepsAux_branchLt (k : ℕ) (x : ι → K) (env : ℕ → K) (lhs rhs : AlgOperand ι K)
    (ltTree geTree : AlgCompTree ι K R) :
    (AlgCompTree.branchLt lhs rhs ltTree geTree).stepsAux k x env =
      1 + if lhs.eval x env < rhs.eval x env then ltTree.stepsAux k x env
        else geTree.stepsAux k x env := rfl

/-- Total number of `comp` and `branchLt` nodes executed from root `(0, x, 0)`. -/
@[expose]
def steps (T : AlgCompTree ι K R) (x : ι → K) : ℕ :=
  T.stepsAux 0 x (fun _ ↦ 0)

/-- Definitional equality for `AlgCompTree.steps`. -/
lemma steps_def :
    (steps : AlgCompTree ι K R → (ι → K) → ℕ) = fun T x ↦ T.stepsAux 0 x (fun _ ↦ 0) := rfl

/-- Unfolding formula for `AlgCompTree.steps`. -/
@[grind =]
lemma steps_apply (T : AlgCompTree ι K R) (x : ι → K) :
    T.steps x = T.stepsAux 0 x (fun _ ↦ 0) := rfl

/-- A leaf takes `0` steps at root. -/
@[simp, grind =]
lemma steps_ret (out : R) (x : ι → K) :
    (AlgCompTree.ret out : AlgCompTree ι K R).steps x = 0 := rfl

/-- The executed step count along any path is bounded above by the tree depth. -/
lemma stepsAux_le_depth (T : AlgCompTree ι K R) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    T.stepsAux k x env ≤ T.depth := by
  induction T generalizing k env with
  | ret _ => simp
  | comp op lhs rhs next ih =>
    simpa [stepsAux_comp, depth_comp] using ih (k + 1) _
  | branchLt lhs rhs ltTree geTree ihLt ihGe =>
    rw [stepsAux_branchLt, depth_branchLt]
    split_ifs
    · exact Nat.add_le_add_left ((ihLt k env).trans (le_max_left _ _)) 1
    · exact Nat.add_le_add_left ((ihGe k env).trans (le_max_right _ _)) 1

/-- The executed root step count `T.steps x` never exceeds `T.depth`. -/
lemma steps_le_depth (T : AlgCompTree ι K R) (x : ι → K) : T.steps x ≤ T.depth :=
  T.stepsAux_le_depth 0 x (fun _ ↦ 0)

/-- Path division-safety predicate from `(k, x, env)`: every `.div` node executed along the path
has a nonzero denominator. -/
@[expose]
def IsSafeOnAux (k : ℕ) (x : ι → K) (env : ℕ → K) : AlgCompTree ι K R → Prop
  | .ret _ => True
  | .comp op lhs rhs next =>
      (op = .div → rhs.eval x env ≠ 0) ∧
        next.IsSafeOnAux (k + 1) x
          (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
  | .branchLt lhs rhs ltTree geTree =>
      if lhs.eval x env < rhs.eval x env then ltTree.IsSafeOnAux k x env
      else geTree.IsSafeOnAux k x env

/-- Every leaf is division-safe. -/
@[simp, grind =]
lemma isSafeOnAux_ret (k : ℕ) (x : ι → K) (env : ℕ → K) (out : R) :
    (AlgCompTree.ret out : AlgCompTree ι K R).IsSafeOnAux k x env ↔ True := Iff.rfl

/-- Division safety at a computation node. -/
@[simp, grind =]
lemma isSafeOnAux_comp (k : ℕ) (x : ι → K) (env : ℕ → K) (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (next : AlgCompTree ι K R) :
    (AlgCompTree.comp op lhs rhs next).IsSafeOnAux k x env ↔
      (op = .div → rhs.eval x env ≠ 0) ∧
        next.IsSafeOnAux (k + 1) x
          (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := Iff.rfl

/-- Division safety at a comparison branch node. -/
@[simp, grind =]
lemma isSafeOnAux_branchLt (k : ℕ) (x : ι → K) (env : ℕ → K) (lhs rhs : AlgOperand ι K)
    (ltTree geTree : AlgCompTree ι K R) :
    (AlgCompTree.branchLt lhs rhs ltTree geTree).IsSafeOnAux k x env ↔
      if lhs.eval x env < rhs.eval x env then ltTree.IsSafeOnAux k x env
      else geTree.IsSafeOnAux k x env := Iff.rfl

/-- Division safety of an `AlgCompTree` on input `x` from root `(0, x, 0)`. -/
@[expose]
def IsSafeOn (T : AlgCompTree ι K R) (x : ι → K) : Prop :=
  T.IsSafeOnAux 0 x (fun _ ↦ 0)

/-- Definitional characterization of `AlgCompTree.IsSafeOn`. -/
lemma isSafeOn_def (T : AlgCompTree ι K R) (x : ι → K) :
    T.IsSafeOn x ↔ T.IsSafeOnAux 0 x (fun _ ↦ 0) := Iff.rfl

/-- Unfolding characterization of `AlgCompTree.IsSafeOn`. -/
@[grind =]
lemma isSafeOn_iff {T : AlgCompTree ι K R} {x : ι → K} :
    T.IsSafeOn x ↔ T.IsSafeOnAux 0 x (fun _ ↦ 0) := Iff.rfl

/-- Every leaf tree is division-safe on every input. -/
@[simp, grind =]
lemma isSafeOn_ret (out : R) (x : ι → K) :
    (AlgCompTree.ret out : AlgCompTree ι K R).IsSafeOn x ↔ True := Iff.rfl

end Semantics

section ReadCoordsAndAdversary

variable {ι K R : Type*} [DecidableEq ι] [Field K] [LinearOrder K]

/-- Finite set of input coordinates read along the execution path of `T` from `(k, x, env)`. -/
@[expose]
def readCoordsAux (k : ℕ) (x : ι → K) (env : ℕ → K) : AlgCompTree ι K R → Finset ι
  | .ret _ => ∅
  | .comp op lhs rhs next =>
      lhs.reads ∪ rhs.reads ∪
        next.readCoordsAux (k + 1) x
          (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
  | .branchLt lhs rhs ltTree geTree =>
      lhs.reads ∪ rhs.reads ∪
        if lhs.eval x env < rhs.eval x env then ltTree.readCoordsAux k x env
        else geTree.readCoordsAux k x env

/-- Leaf nodes read no input coordinates. -/
@[simp, grind =]
lemma readCoordsAux_ret (k : ℕ) (x : ι → K) (env : ℕ → K) (out : R) :
    (AlgCompTree.ret out : AlgCompTree ι K R).readCoordsAux k x env = ∅ := rfl

/-- Read coordinates at a computation node. -/
@[simp, grind =]
lemma readCoordsAux_comp (k : ℕ) (x : ι → K) (env : ℕ → K) (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (next : AlgCompTree ι K R) :
    (AlgCompTree.comp op lhs rhs next).readCoordsAux k x env =
      lhs.reads ∪ rhs.reads ∪
        next.readCoordsAux (k + 1) x
          (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := rfl

/-- Read coordinates at a comparison branch node. -/
@[simp, grind =]
lemma readCoordsAux_branchLt (k : ℕ) (x : ι → K) (env : ℕ → K) (lhs rhs : AlgOperand ι K)
    (ltTree geTree : AlgCompTree ι K R) :
    (AlgCompTree.branchLt lhs rhs ltTree geTree).readCoordsAux k x env =
      lhs.reads ∪ rhs.reads ∪
        if lhs.eval x env < rhs.eval x env then ltTree.readCoordsAux k x env
        else geTree.readCoordsAux k x env := rfl

/-- Finite set of input coordinates read along the root execution path on `x`. -/
@[expose]
def readCoords (T : AlgCompTree ι K R) (x : ι → K) : Finset ι :=
  T.readCoordsAux 0 x (fun _ ↦ 0)

/-- Definitional equality for `AlgCompTree.readCoords`. -/
lemma readCoords_def :
    (readCoords : AlgCompTree ι K R → (ι → K) → Finset ι) =
      fun T x ↦ T.readCoordsAux 0 x (fun _ ↦ 0) := rfl

/-- Unfolding formula for `AlgCompTree.readCoords`. -/
@[grind =]
lemma readCoords_apply (T : AlgCompTree ι K R) (x : ι → K) :
    T.readCoords x = T.readCoordsAux 0 x (fun _ ↦ 0) := rfl

/-- Leaf trees read no input coordinates at root. -/
@[simp, grind =]
lemma readCoords_ret (out : R) (x : ι → K) :
    (AlgCompTree.ret out : AlgCompTree ι K R).readCoords x = ∅ := rfl

/-- Each computation or branch step inspects at most two input operands, so the total number of
distinct coordinates read along a path is at most `2 * stepsAux`. -/
lemma readCoordsAux_card_le_two_mul_stepsAux (T : AlgCompTree ι K R) (k : ℕ) (x : ι → K)
    (env : ℕ → K) : (T.readCoordsAux k x env).card ≤ 2 * T.stepsAux k x env := by
  induction T generalizing k env with
  | ret _ => simp
  | comp op lhs rhs next ih =>
    rw [readCoordsAux_comp, stepsAux_comp]
    have hl : lhs.reads.card ≤ 1 := lhs.reads_card_le_one
    have hr : rhs.reads.card ≤ 1 := rhs.reads_card_le_one
    have hnext := ih (k + 1) (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
    have hc := (Finset.card_union_le (lhs.reads ∪ rhs.reads) _).trans
      (Nat.add_le_add (Finset.card_union_le lhs.reads rhs.reads) hnext)
    omega
  | branchLt lhs rhs ltTree geTree ihLt ihGe =>
    rw [readCoordsAux_branchLt, stepsAux_branchLt]
    have hl : lhs.reads.card ≤ 1 := lhs.reads_card_le_one
    have hr : rhs.reads.card ≤ 1 := rhs.reads_card_le_one
    split_ifs with hlt
    · have hc := (Finset.card_union_le (lhs.reads ∪ rhs.reads) _).trans
        (Nat.add_le_add (Finset.card_union_le lhs.reads rhs.reads) (ihLt k env))
      omega
    · have hc := (Finset.card_union_le (lhs.reads ∪ rhs.reads) _).trans
        (Nat.add_le_add (Finset.card_union_le lhs.reads rhs.reads) (ihGe k env))
      omega

/-- The root read-coordinate budget satisfies `(T.readCoords x).card ≤ 2 * T.steps x`. -/
lemma readCoords_card_le_two_mul_steps (T : AlgCompTree ι K R) (x : ι → K) :
    (T.readCoords x).card ≤ 2 * T.steps x :=
  T.readCoordsAux_card_le_two_mul_stepsAux 0 x (fun _ ↦ 0)

private lemma eqOn_readCoordsAux_bundle (T : AlgCompTree ι K R) (k : ℕ) (x x' : ι → K)
    (env : ℕ → K) (hx : ∀ i ∈ T.readCoordsAux k x env, x' i = x i) :
    T.evalAux k x' env = T.evalAux k x env ∧
      T.stepsAux k x' env = T.stepsAux k x env ∧
      (T.IsSafeOnAux k x' env ↔ T.IsSafeOnAux k x env) ∧
      T.readCoordsAux k x' env = T.readCoordsAux k x env := by
  induction T generalizing k env with
  | ret _ => simp
  | comp op lhs rhs next ih =>
    have hsubL : lhs.reads ⊆ (AlgCompTree.comp op lhs rhs next).readCoordsAux k x env := by
      intro i hi; simp [hi]
    have hsubR : rhs.reads ⊆ (AlgCompTree.comp op lhs rhs next).readCoordsAux k x env := by
      intro i hi; simp [hi]
    have hsubN : next.readCoordsAux (k + 1) x
        (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) ⊆
        (AlgCompTree.comp op lhs rhs next).readCoordsAux k x env := by
      intro i hi; simp [hi]
    have hlhs : lhs.eval x' env = lhs.eval x env :=
      AlgOperand.eval_congr_reads fun i hi ↦ hx i (hsubL hi)
    have hrhs : rhs.eval x' env = rhs.eval x env :=
      AlgOperand.eval_congr_reads fun i hi ↦ hx i (hsubR hi)
    obtain ⟨he, hs, hsafe, hr⟩ := ih (k + 1)
      (Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env)))
      (fun i hi ↦ hx i (hsubN hi))
    simp only [evalAux_comp, stepsAux_comp, isSafeOnAux_comp, readCoordsAux_comp, hlhs, hrhs]
    exact ⟨he, by rw [hs], by rw [hsafe], by rw [hr]⟩
  | branchLt lhs rhs ltTree geTree ihLt ihGe =>
    have hsubL : lhs.reads ⊆
        (AlgCompTree.branchLt lhs rhs ltTree geTree).readCoordsAux k x env := by
      intro i hi; simp [hi]
    have hsubR : rhs.reads ⊆
        (AlgCompTree.branchLt lhs rhs ltTree geTree).readCoordsAux k x env := by
      intro i hi; simp [hi]
    have hlhs : lhs.eval x' env = lhs.eval x env :=
      AlgOperand.eval_congr_reads fun i hi ↦ hx i (hsubL hi)
    have hrhs : rhs.eval x' env = rhs.eval x env :=
      AlgOperand.eval_congr_reads fun i hi ↦ hx i (hsubR hi)
    simp only [evalAux_branchLt, stepsAux_branchLt, isSafeOnAux_branchLt,
      readCoordsAux_branchLt, hlhs, hrhs]
    split_ifs with hlt
    · have hsubB : ltTree.readCoordsAux k x env ⊆
          (AlgCompTree.branchLt lhs rhs ltTree geTree).readCoordsAux k x env := by
        intro i hi; simp [hlt, hi]
      obtain ⟨he, hs, hsafe, hr⟩ := ihLt k env fun i hi ↦ hx i (hsubB hi)
      exact ⟨he, by rw [hs], hsafe, by rw [hr]⟩
    · have hsubB : geTree.readCoordsAux k x env ⊆
          (AlgCompTree.branchLt lhs rhs ltTree geTree).readCoordsAux k x env := by
        intro i hi; simp [hlt, hi]
      obtain ⟨he, hs, hsafe, hr⟩ := ihGe k env fun i hi ↦ hx i (hsubB hi)
      exact ⟨he, by rw [hs], hsafe, by rw [hr]⟩

/-- Path-perturbation invariance for `evalAux`: changing coordinates outside `readCoordsAux` leaves
evaluation unchanged. -/
lemma evalAux_eq_of_eqOn_readCoordsAux {T : AlgCompTree ι K R} {k : ℕ} {x x' : ι → K}
    {env : ℕ → K} (hx : ∀ i ∈ T.readCoordsAux k x env, x' i = x i) :
    T.evalAux k x' env = T.evalAux k x env :=
  (eqOn_readCoordsAux_bundle T k x x' env hx).1

/-- Path-perturbation invariance for `stepsAux`. -/
lemma stepsAux_eq_of_eqOn_readCoordsAux {T : AlgCompTree ι K R} {k : ℕ} {x x' : ι → K}
    {env : ℕ → K} (hx : ∀ i ∈ T.readCoordsAux k x env, x' i = x i) :
    T.stepsAux k x' env = T.stepsAux k x env :=
  (eqOn_readCoordsAux_bundle T k x x' env hx).2.1

/-- Path-perturbation invariance for `IsSafeOnAux`. -/
lemma isSafeOnAux_iff_of_eqOn_readCoordsAux {T : AlgCompTree ι K R} {k : ℕ} {x x' : ι → K}
    {env : ℕ → K} (hx : ∀ i ∈ T.readCoordsAux k x env, x' i = x i) :
    T.IsSafeOnAux k x' env ↔ T.IsSafeOnAux k x env :=
  (eqOn_readCoordsAux_bundle T k x x' env hx).2.2.1

/-- Path-perturbation invariance for `readCoordsAux`. -/
lemma readCoordsAux_eq_of_eqOn_readCoordsAux {T : AlgCompTree ι K R} {k : ℕ} {x x' : ι → K}
    {env : ℕ → K} (hx : ∀ i ∈ T.readCoordsAux k x env, x' i = x i) :
    T.readCoordsAux k x' env = T.readCoordsAux k x env :=
  (eqOn_readCoordsAux_bundle T k x x' env hx).2.2.2

/-- Path-perturbation invariance for root evaluation `T.eval`. -/
lemma eval_eq_of_eqOn_readCoords {T : AlgCompTree ι K R} {x x' : ι → K}
    (hx : ∀ i ∈ T.readCoords x, x' i = x i) : T.eval x' = T.eval x :=
  evalAux_eq_of_eqOn_readCoordsAux hx

/-- Path-perturbation invariance for root step count `T.steps`. -/
lemma steps_eq_of_eqOn_readCoords {T : AlgCompTree ι K R} {x x' : ι → K}
    (hx : ∀ i ∈ T.readCoords x, x' i = x i) : T.steps x' = T.steps x :=
  stepsAux_eq_of_eqOn_readCoordsAux hx

/-- Path-perturbation invariance for root division safety `T.IsSafeOn`. -/
lemma isSafeOn_iff_of_eqOn_readCoords {T : AlgCompTree ι K R} {x x' : ι → K}
    (hx : ∀ i ∈ T.readCoords x, x' i = x i) : T.IsSafeOn x' ↔ T.IsSafeOn x :=
  isSafeOnAux_iff_of_eqOn_readCoordsAux hx

/-- Path-perturbation invariance for root read coordinates `T.readCoords`. -/
lemma readCoords_eq_of_eqOn_readCoords {T : AlgCompTree ι K R} {x x' : ι → K}
    (hx : ∀ i ∈ T.readCoords x, x' i = x i) : T.readCoords x' = T.readCoords x :=
  readCoordsAux_eq_of_eqOn_readCoordsAux hx

/-- Single-coordinate sensitivity adversary lower bound over a finite coordinate type `ι`: if `T`
solves relation `Sol` everywhere and at base input `x₀` every coordinate `j : ι` can be perturbed
to invalidate `T.eval x₀`, then `Fintype.card ι ≤ 2 * T.steps x₀`. -/
theorem card_le_two_mul_steps_of_single_coord_sensitive [Fintype ι]
    (T : AlgCompTree ι K R) (Sol : (ι → K) → R → Prop)
    (hsol : ∀ x, Sol x (T.eval x)) (x₀ : ι → K)
    (hsens : ∀ j : ι, ∃ v : K, ¬ Sol (Function.update x₀ j v) (T.eval x₀)) :
    Fintype.card ι ≤ 2 * T.steps x₀ := by
  have hsub : (Finset.univ : Finset ι) ⊆ T.readCoords x₀ := by
    intro j _
    by_contra hj
    obtain ⟨v, hv⟩ := hsens j
    have heval : T.eval (Function.update x₀ j v) = T.eval x₀ := by
      refine eval_eq_of_eqOn_readCoords fun i hi ↦ ?_
      have hne : i ≠ j := fun heq ↦ hj (heq ▸ hi)
      exact Function.update_of_ne hne v x₀
    exact hv (heval ▸ hsol (Function.update x₀ j v))
  exact (Finset.card_le_card hsub).trans (T.readCoords_card_le_two_mul_steps x₀)

/-- Single-coordinate sensitivity adversary depth lower bound over a finite coordinate type `ι`. -/
theorem card_le_two_mul_depth_of_single_coord_sensitive [Fintype ι]
    (T : AlgCompTree ι K R) (Sol : (ι → K) → R → Prop)
    (hsol : ∀ x, Sol x (T.eval x)) (x₀ : ι → K)
    (hsens : ∀ j : ι, ∃ v : K, ¬ Sol (Function.update x₀ j v) (T.eval x₀)) :
    Fintype.card ι ≤ 2 * T.depth :=
  (T.card_le_two_mul_steps_of_single_coord_sensitive Sol hsol x₀ hsens).trans
    (Nat.mul_le_mul_left 2 (T.steps_le_depth x₀))

end ReadCoordsAndAdversary

section FinAdversary

variable {K R : Type*} [Field K] [LinearOrder K]

/-- Single-coordinate sensitivity adversary lower bound on `Fin n → K`: `n ≤ 2 * T.steps x₀`. -/
theorem fin_le_two_mul_steps_of_single_coord_sensitive {n : ℕ}
    (T : AlgCompTree (Fin n) K R) (Sol : (Fin n → K) → R → Prop)
    (hsol : ∀ x, Sol x (T.eval x)) (x₀ : Fin n → K)
    (hsens : ∀ j : Fin n, ∃ v : K, ¬ Sol (Function.update x₀ j v) (T.eval x₀)) :
    n ≤ 2 * T.steps x₀ := by
  simpa [Fintype.card_fin] using
    T.card_le_two_mul_steps_of_single_coord_sensitive Sol hsol x₀ hsens

/-- Single-coordinate sensitivity adversary depth lower bound on `Fin n → K`:
`n ≤ 2 * T.depth`. -/
theorem fin_le_two_mul_depth_of_single_coord_sensitive {n : ℕ}
    (T : AlgCompTree (Fin n) K R) (Sol : (Fin n → K) → R → Prop)
    (hsol : ∀ x, Sol x (T.eval x)) (x₀ : Fin n → K)
    (hsens : ∀ j : Fin n, ∃ v : K, ¬ Sol (Function.update x₀ j v) (T.eval x₀)) :
    n ≤ 2 * T.depth := by
  simpa [Fintype.card_fin] using
    T.card_le_two_mul_depth_of_single_coord_sensitive Sol hsol x₀ hsens

end FinAdversary

end AlgCompTree

end ComputationTree

end PaperLib.Computability
