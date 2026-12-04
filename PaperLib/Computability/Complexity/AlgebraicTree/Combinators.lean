module

public import PaperLib.Computability.Complexity.AlgebraicTree.Program
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebraic Program Combinators and Inner Product Evaluation

This module defines standard algebraic tree program combinators over `AlgProg` together with their
worst-case depth bounds, path division-safety guarantees, and operational correctness:

- Elementary arithmetic emission (`emitOp`, `addOp`, `subOp`, `mulOp`, `divOp`) of depth `1`.
- Boolean comparisons (`cmpLt`, `cmpLe`) and conditional branching (`ifLt`, `ifLe`).
- Bounded loops over finite index types (`forFin`) and lists (`foldlList`).
- Verified inner product builder `dotProductProg` of depth at most `2 * n` with unconditional
  division safety and exact finite-sum correctness (`dotProductProg_runAux`).

## Main declarations

- `PaperLib.Computability.emitOp`, `PaperLib.Computability.addOp`,
  `PaperLib.Computability.subOp`, `PaperLib.Computability.mulOp`,
  `PaperLib.Computability.divOp`: single-operation algebraic program builders.
- `PaperLib.Computability.cmpLt`, `PaperLib.Computability.cmpLe`,
  `PaperLib.Computability.ifLt`, `PaperLib.Computability.ifLe`:
  comparison and branching combinators.
- `PaperLib.Computability.forFin`, `PaperLib.Computability.foldlList`: bounded loop combinators.
- `PaperLib.Computability.dotProductProg`, `PaperLib.Computability.hasDepthLe_dotProductProg`,
  `PaperLib.Computability.dotProductProg_runAux`: verified algebraic dot-product builder.

## References

- Peter Bürgisser, Michael Clausen, and M. Amin Shokrollahi, *Algebraic Complexity Theory*,
  Grundlehren der mathematischen Wissenschaften, vol. 315, Springer-Verlag, Berlin, 1997,
  ISBN 978-3-540-60582-9.
-/

public section

namespace PaperLib.Computability

section ArithmeticAndComparison

/-- Emits a single binary arithmetic operation `op lhs rhs` and returns the allocated register
operand. -/
@[expose] def emitOp {ι K : Type*} (op : AlgBinOp) (lhs rhs : AlgOperand ι K) :
    AlgProg ι K (AlgOperand ι K) :=
  .emit op lhs rhs .ret

/-- Unfolding formula for `emitOp`. -/
lemma emitOp_def {ι K : Type*} (op : AlgBinOp) (lhs rhs : AlgOperand ι K) :
    emitOp op lhs rhs = .emit op lhs rhs .ret := rfl

/-- Emits an addition `lhs + rhs`. -/
@[expose] def addOp {ι K : Type*} (lhs rhs : AlgOperand ι K) : AlgProg ι K (AlgOperand ι K) :=
  emitOp .add lhs rhs

/-- Unfolding formula for `addOp`. -/
lemma addOp_def {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    addOp lhs rhs = emitOp .add lhs rhs := rfl

/-- Emits a subtraction `lhs - rhs`. -/
@[expose] def subOp {ι K : Type*} (lhs rhs : AlgOperand ι K) : AlgProg ι K (AlgOperand ι K) :=
  emitOp .sub lhs rhs

/-- Unfolding formula for `subOp`. -/
lemma subOp_def {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    subOp lhs rhs = emitOp .sub lhs rhs := rfl

/-- Emits a multiplication `lhs * rhs`. -/
@[expose] def mulOp {ι K : Type*} (lhs rhs : AlgOperand ι K) : AlgProg ι K (AlgOperand ι K) :=
  emitOp .mul lhs rhs

/-- Unfolding formula for `mulOp`. -/
lemma mulOp_def {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    mulOp lhs rhs = emitOp .mul lhs rhs := rfl

/-- Emits a division `lhs / rhs`. -/
@[expose] def divOp {ι K : Type*} (lhs rhs : AlgOperand ι K) : AlgProg ι K (AlgOperand ι K) :=
  emitOp .div lhs rhs

/-- Unfolding formula for `divOp`. -/
lemma divOp_def {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    divOp lhs rhs = emitOp .div lhs rhs := rfl

/-- Single arithmetic operation depth bound `1`. -/
@[simp]
lemma hasDepthLe_emitOp {ι K : Type*} (op : AlgBinOp) (lhs rhs : AlgOperand ι K) :
    (emitOp op lhs rhs).HasDepthLe 1 := by
  rw [emitOp_def, AlgProg.hasDepthLe_emit]
  exact ⟨le_rfl, fun _ ↦ (AlgProg.hasDepthLe_ret _ 0).mpr trivial⟩

/-- `addOp` has depth at most `1`. -/
@[simp] lemma hasDepthLe_addOp {ι K : Type*} (l r : AlgOperand ι K) : (addOp l r).HasDepthLe 1 :=
  hasDepthLe_emitOp .add l r

/-- `subOp` has depth at most `1`. -/
@[simp] lemma hasDepthLe_subOp {ι K : Type*} (l r : AlgOperand ι K) : (subOp l r).HasDepthLe 1 :=
  hasDepthLe_emitOp .sub l r

/-- `mulOp` has depth at most `1`. -/
@[simp] lemma hasDepthLe_mulOp {ι K : Type*} (l r : AlgOperand ι K) : (mulOp l r).HasDepthLe 1 :=
  hasDepthLe_emitOp .mul l r

/-- `divOp` has depth at most `1`. -/
@[simp] lemma hasDepthLe_divOp {ι K : Type*} (l r : AlgOperand ι K) : (divOp l r).HasDepthLe 1 :=
  hasDepthLe_emitOp .div l r

/-- Operational execution of `emitOp op lhs rhs` allocates register `k`, stores
`op.apply (lhs.eval x env) (rhs.eval x env)`, and returns `.var k`. -/
@[simp, grind =]
lemma runAux_emitOp {ι K : Type*} [Field K] [LinearOrder K] (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (emitOp op lhs rhs).runAux x k env =
      (.var k, k + 1, Function.update env k (op.apply (lhs.eval x env) (rhs.eval x env))) := by
  rw [emitOp_def, AlgProg.runAux_emit, AlgProg.runAux_ret]

/-- Execution of `addOp`. -/
@[simp] lemma runAux_addOp {ι K : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (addOp lhs rhs).runAux x k env =
      (.var k, k + 1, Function.update env k (lhs.eval x env + rhs.eval x env)) := by
  rw [addOp_def, runAux_emitOp, AlgBinOp.apply_add]

/-- Execution of `subOp`. -/
@[simp] lemma runAux_subOp {ι K : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (subOp lhs rhs).runAux x k env =
      (.var k, k + 1, Function.update env k (lhs.eval x env - rhs.eval x env)) := by
  rw [subOp_def, runAux_emitOp, AlgBinOp.apply_sub]

/-- Execution of `mulOp`. -/
@[simp] lemma runAux_mulOp {ι K : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (mulOp lhs rhs).runAux x k env =
      (.var k, k + 1, Function.update env k (lhs.eval x env * rhs.eval x env)) := by
  rw [mulOp_def, runAux_emitOp, AlgBinOp.apply_mul]

/-- Execution of `divOp`. -/
@[simp] lemma runAux_divOp {ι K : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (divOp lhs rhs).runAux x k env =
      (.var k, k + 1, Function.update env k (lhs.eval x env / rhs.eval x env)) := by
  rw [divOp_def, runAux_emitOp, AlgBinOp.apply_div]

/-- Division safety characterization for `emitOp`. -/
@[simp, grind =]
lemma hasSafeExecFrom_emitOp_iff {ι K : Type*} [Field K] [LinearOrder K] (op : AlgBinOp)
    (lhs rhs : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (emitOp op lhs rhs).HasSafeExecFrom k x env ↔ (op = .div → rhs.eval x env ≠ 0) := by
  rw [emitOp_def, AlgProg.hasSafeExecFrom_emit, AlgProg.hasSafeExecFrom_ret, and_true]

/-- `addOp` is always division-safe. -/
@[simp] lemma hasSafeExecFrom_addOp {ι K : Type*} [Field K] [LinearOrder K]
    (l r : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (addOp l r).HasSafeExecFrom k x env := by
  rw [addOp_def, hasSafeExecFrom_emitOp_iff]
  intro h; cases h

/-- `subOp` is always division-safe. -/
@[simp] lemma hasSafeExecFrom_subOp {ι K : Type*} [Field K] [LinearOrder K]
    (l r : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (subOp l r).HasSafeExecFrom k x env := by
  rw [subOp_def, hasSafeExecFrom_emitOp_iff]
  intro h; cases h

/-- `mulOp` is always division-safe. -/
@[simp] lemma hasSafeExecFrom_mulOp {ι K : Type*} [Field K] [LinearOrder K]
    (l r : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (mulOp l r).HasSafeExecFrom k x env := by
  rw [mulOp_def, hasSafeExecFrom_emitOp_iff]
  intro h; cases h

/-- `divOp` is division-safe if and only if its denominator is nonzero. -/
@[simp] lemma hasSafeExecFrom_divOp_iff {ι K : Type*} [Field K] [LinearOrder K]
    (l r : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (divOp l r).HasSafeExecFrom k x env ↔ r.eval x env ≠ 0 := by
  rw [divOp_def, hasSafeExecFrom_emitOp_iff]
  simp only [true_implies]

/-- Boolean comparison program returning `true` iff `lhs < rhs`. -/
@[expose] def cmpLt {ι K : Type*} (lhs rhs : AlgOperand ι K) : AlgProg ι K Bool :=
  .branchLt lhs rhs (.ret true) (.ret false)

/-- Unfolding formula for `cmpLt`. -/
lemma cmpLt_def {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    cmpLt lhs rhs = .branchLt lhs rhs (.ret true) (.ret false) := rfl

/-- Boolean comparison program returning `true` iff `lhs ≤ rhs` (via `¬ (rhs < lhs)`). -/
@[expose] def cmpLe {ι K : Type*} (lhs rhs : AlgOperand ι K) : AlgProg ι K Bool :=
  .branchLt rhs lhs (.ret false) (.ret true)

/-- Unfolding formula for `cmpLe`. -/
lemma cmpLe_def {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    cmpLe lhs rhs = .branchLt rhs lhs (.ret false) (.ret true) := rfl

/-- `cmpLt` has depth at most `1`. -/
@[simp]
lemma hasDepthLe_cmpLt {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    (cmpLt lhs rhs).HasDepthLe 1 := by
  rw [cmpLt_def, AlgProg.hasDepthLe_branchLt]
  exact ⟨le_rfl, (AlgProg.hasDepthLe_ret _ 0).mpr trivial, (AlgProg.hasDepthLe_ret _ 0).mpr trivial⟩

/-- `cmpLe` has depth at most `1`. -/
@[simp]
lemma hasDepthLe_cmpLe {ι K : Type*} (lhs rhs : AlgOperand ι K) :
    (cmpLe lhs rhs).HasDepthLe 1 := by
  rw [cmpLe_def, AlgProg.hasDepthLe_branchLt]
  exact ⟨le_rfl, (AlgProg.hasDepthLe_ret _ 0).mpr trivial, (AlgProg.hasDepthLe_ret _ 0).mpr trivial⟩

/-- `cmpLt` is always division-safe. -/
@[simp]
lemma hasSafeExecFrom_cmpLt {ι K : Type*} [Field K] [LinearOrder K]
    (lhs rhs : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (cmpLt lhs rhs).HasSafeExecFrom k x env := by
  rw [cmpLt_def, AlgProg.hasSafeExecFrom_branchLt]
  split_ifs <;> exact (AlgProg.hasSafeExecFrom_ret k x env _).mpr trivial

/-- `cmpLe` is always division-safe. -/
@[simp]
lemma hasSafeExecFrom_cmpLe {ι K : Type*} [Field K] [LinearOrder K]
    (lhs rhs : AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (cmpLe lhs rhs).HasSafeExecFrom k x env := by
  rw [cmpLe_def, AlgProg.hasSafeExecFrom_branchLt]
  split_ifs <;> exact (AlgProg.hasSafeExecFrom_ret k x env _).mpr trivial

/-- Execution of `cmpLt` decides `lhs.eval x env < rhs.eval x env`. -/
@[simp, grind =]
lemma runAux_cmpLt {ι K : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (cmpLt lhs rhs).runAux x k env = (decide (lhs.eval x env < rhs.eval x env), k, env) := by
  rw [cmpLt_def, AlgProg.runAux_branchLt, AlgProg.runAux_ret, AlgProg.runAux_ret]
  split_ifs with h <;> simp [h]

/-- Execution of `cmpLe` decides `lhs.eval x env ≤ rhs.eval x env`. -/
@[simp, grind =]
lemma runAux_cmpLe {ι K : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (cmpLe lhs rhs).runAux x k env = (decide (lhs.eval x env ≤ rhs.eval x env), k, env) := by
  rw [cmpLe_def, AlgProg.runAux_branchLt, AlgProg.runAux_ret, AlgProg.runAux_ret]
  split_ifs with h <;> simp [not_lt.mp, not_le.mpr, h]

/-- Conditional branching on `lhs < rhs`. -/
@[expose] def ifLt {ι K α : Type*} (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α) :
    AlgProg ι K α :=
  .branchLt lhs rhs ltBr geBr

/-- Unfolding formula for `ifLt`. -/
lemma ifLt_def {ι K α : Type*} (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α) :
    ifLt lhs rhs ltBr geBr = .branchLt lhs rhs ltBr geBr := rfl

/-- Conditional branching on `lhs ≤ rhs` (via `¬ (rhs < lhs)`). -/
@[expose] def ifLe {ι K α : Type*} (lhs rhs : AlgOperand ι K) (leBr gtBr : AlgProg ι K α) :
    AlgProg ι K α :=
  .branchLt rhs lhs gtBr leBr

/-- Unfolding formula for `ifLe`. -/
lemma ifLe_def {ι K α : Type*} (lhs rhs : AlgOperand ι K) (leBr gtBr : AlgProg ι K α) :
    ifLe lhs rhs leBr gtBr = .branchLt rhs lhs gtBr leBr := rfl

/-- Depth bound for `ifLt`. -/
lemma hasDepthLe_ifLt {ι K α : Type*} {lhs rhs : AlgOperand ι K} {ltBr geBr : AlgProg ι K α}
    {d : ℕ} (hlt : ltBr.HasDepthLe d) (hge : geBr.HasDepthLe d) :
    (ifLt lhs rhs ltBr geBr).HasDepthLe (d + 1) := by
  rw [ifLt_def, AlgProg.hasDepthLe_branchLt]
  exact ⟨Nat.le_add_left 1 d, by simpa using hlt, by simpa using hge⟩

/-- Depth bound for `ifLe`. -/
lemma hasDepthLe_ifLe {ι K α : Type*} {lhs rhs : AlgOperand ι K} {leBr gtBr : AlgProg ι K α}
    {d : ℕ} (hle : leBr.HasDepthLe d) (hgt : gtBr.HasDepthLe d) :
    (ifLe lhs rhs leBr gtBr).HasDepthLe (d + 1) := by
  rw [ifLe_def, AlgProg.hasDepthLe_branchLt]
  exact ⟨Nat.le_add_left 1 d, by simpa using hgt, by simpa using hle⟩

/-- Execution of `ifLt`. -/
@[simp, grind =]
lemma runAux_ifLt {ι K α : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (ltBr geBr : AlgProg ι K α) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (ifLt lhs rhs ltBr geBr).runAux x k env =
      if lhs.eval x env < rhs.eval x env then ltBr.runAux x k env else geBr.runAux x k env := by
  rw [ifLt_def, AlgProg.runAux_branchLt]

/-- Execution of `ifLe`. -/
@[simp, grind =]
lemma runAux_ifLe {ι K α : Type*} [Field K] [LinearOrder K] (lhs rhs : AlgOperand ι K)
    (leBr gtBr : AlgProg ι K α) (x : ι → K) (k : ℕ) (env : ℕ → K) :
    (ifLe lhs rhs leBr gtBr).runAux x k env =
      if lhs.eval x env ≤ rhs.eval x env then leBr.runAux x k env else gtBr.runAux x k env := by
  rw [ifLe_def, AlgProg.runAux_branchLt]
  rcases le_or_gt (lhs.eval x env) (rhs.eval x env) with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

/-- Division safety of `ifLt`. -/
@[simp, grind =]
lemma hasSafeExecFrom_ifLt {ι K α : Type*} [Field K] [LinearOrder K]
    (lhs rhs : AlgOperand ι K) (ltBr geBr : AlgProg ι K α) (k : ℕ) (x : ι → K)
    (env : ℕ → K) :
    (ifLt lhs rhs ltBr geBr).HasSafeExecFrom k x env ↔
      if lhs.eval x env < rhs.eval x env then ltBr.HasSafeExecFrom k x env
      else geBr.HasSafeExecFrom k x env := by
  rw [ifLt_def, AlgProg.hasSafeExecFrom_branchLt]

/-- Division safety of `ifLe`. -/
@[simp, grind =]
lemma hasSafeExecFrom_ifLe {ι K α : Type*} [Field K] [LinearOrder K]
    (lhs rhs : AlgOperand ι K) (leBr gtBr : AlgProg ι K α) (k : ℕ) (x : ι → K)
    (env : ℕ → K) :
    (ifLe lhs rhs leBr gtBr).HasSafeExecFrom k x env ↔
      if lhs.eval x env ≤ rhs.eval x env then leBr.HasSafeExecFrom k x env
      else gtBr.HasSafeExecFrom k x env := by
  rw [ifLe_def, AlgProg.hasSafeExecFrom_branchLt]
  rcases le_or_gt (lhs.eval x env) (rhs.eval x env) with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

end ArithmeticAndComparison

section LoopsAndDotProduct

/-- Monadic fold over `Fin n` in `AlgProg`. -/
@[expose] def forFin {ι K α : Type*} :
    (n : ℕ) → (Fin n → α → AlgProg ι K α) → α → AlgProg ι K α
  | 0, _, init => .ret init
  | n + 1, step, init => (step 0 init).bind (forFin n fun i ↦ step i.succ)

/-- Base case `n = 0` for `forFin`. -/
@[simp, grind =]
lemma forFin_zero {ι K α : Type*} (step : Fin 0 → α → AlgProg ι K α) (init : α) :
    forFin 0 step init = .ret init := rfl

/-- Step equation `n + 1` for `forFin`. -/
@[simp, grind =]
lemma forFin_succ {ι K α : Type*} (n : ℕ) (step : Fin (n + 1) → α → AlgProg ι K α)
    (init : α) :
    forFin (n + 1) step init = (step 0 init).bind (forFin n fun i ↦ step i.succ) := rfl

/-- Depth bound `n * d` for `forFin` when every step has depth at most `d`. -/
lemma hasDepthLe_forFin {ι K α : Type*} {n d : ℕ} {step : Fin n → α → AlgProg ι K α}
    (init : α) (hstep : ∀ i a, (step i a).HasDepthLe d) :
    (forFin n step init).HasDepthLe (n * d) := by
  induction n generalizing init with
  | zero =>
    rw [forFin_zero, Nat.zero_mul]
    exact (AlgProg.hasDepthLe_ret init 0).mpr trivial
  | succ n ih =>
    rw [forFin_succ, Nat.succ_mul, Nat.add_comm (n * d) d]
    exact (hstep 0 init).bind fun a ↦ ih a fun i b ↦ hstep i.succ b

/-- Postcondition preservation across `forFin`. -/
lemma allReturns_forFin {ι K α : Type*} {n : ℕ} {step : Fin n → α → AlgProg ι K α}
    {init : α} {Q : α → Prop} (hinit : Q init)
    (hstep : ∀ i a, Q a → (step i a).AllReturns Q) :
    (forFin n step init).AllReturns Q := by
  induction n generalizing init with
  | zero => exact (AlgProg.allReturns_ret init Q).mpr hinit
  | succ n ih =>
    rw [forFin_succ]
    exact (hstep 0 init hinit).bind fun a ha ↦ ih ha fun i b hb ↦ hstep i.succ b hb

/-- Division safety of `forFin` when every step is safe from every reachable counter and
environment. -/
lemma hasSafeExecFrom_forFin {ι K α : Type*} [Field K] [LinearOrder K] {n : ℕ}
    {step : Fin n → α → AlgProg ι K α} (init : α) (k : ℕ) (x : ι → K) (env : ℕ → K)
    (hsafe : ∀ i a k' env', k ≤ k' → (∀ j < k, env' j = env j) →
      (step i a).HasSafeExecFrom k' x env') :
    (forFin n step init).HasSafeExecFrom k x env := by
  induction n generalizing init k env with
  | zero =>
    rw [forFin_zero]
    exact (AlgProg.hasSafeExecFrom_ret k x env init).mpr trivial
  | succ n ih =>
    rw [forFin_succ, AlgProg.hasSafeExecFrom_bind]
    refine ⟨hsafe 0 init k env le_rfl (fun _ _ ↦ rfl), ?_⟩
    set r := (step 0 init).runAux x k env
    refine ih r.1 r.2.1 r.2.2 fun i a k' env' hk' henv' ↦
      hsafe i.succ a k' env' ((AlgProg.le_runAux_reg _ x k env).trans hk') fun j hj ↦ ?_
    rw [henv' j (lt_of_lt_of_le hj (AlgProg.le_runAux_reg _ x k env)),
      AlgProg.runAux_env_eq_of_lt _ x k env hj]

/-- Monadic fold over a list in `AlgProg`. -/
@[expose] def foldlList {ι K α β : Type*} :
    List β → (α → β → AlgProg ι K α) → α → AlgProg ι K α
  | [], _, init => .ret init
  | b :: bs, step, init => (step init b).bind (foldlList bs step)

/-- Base case `[]` for `foldlList`. -/
@[simp, grind =]
lemma foldlList_nil {ι K α β : Type*} (step : α → β → AlgProg ι K α) (init : α) :
    foldlList [] step init = .ret init := rfl

/-- Step equation `b :: bs` for `foldlList`. -/
@[simp, grind =]
lemma foldlList_cons {ι K α β : Type*} (b : β) (bs : List β)
    (step : α → β → AlgProg ι K α) (init : α) :
    foldlList (b :: bs) step init = (step init b).bind (foldlList bs step) := rfl

/-- Depth bound `xs.length * d` for `foldlList`. -/
lemma hasDepthLe_foldlList {ι K α β : Type*} {xs : List β} {d : ℕ}
    {step : α → β → AlgProg ι K α} (init : α)
    (hstep : ∀ a b, b ∈ xs → (step a b).HasDepthLe d) :
    (foldlList xs step init).HasDepthLe (xs.length * d) := by
  induction xs generalizing init with
  | nil =>
    rw [foldlList_nil, List.length_nil, Nat.zero_mul]
    exact (AlgProg.hasDepthLe_ret init 0).mpr trivial
  | cons b bs ih =>
    rw [foldlList_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (hstep init b List.mem_cons_self).bind fun a ↦
      ih a fun a' b' hb' ↦ hstep a' b' (List.mem_cons_of_mem b hb')

/-- Postcondition preservation across `foldlList`. -/
lemma allReturns_foldlList {ι K α β : Type*} {xs : List β} {step : α → β → AlgProg ι K α}
    {init : α} {Q : α → Prop} (hinit : Q init)
    (hstep : ∀ a b, b ∈ xs → Q a → (step a b).AllReturns Q) :
    (foldlList xs step init).AllReturns Q := by
  induction xs generalizing init with
  | nil => exact (AlgProg.allReturns_ret init Q).mpr hinit
  | cons b bs ih =>
    rw [foldlList_cons]
    exact (hstep init b List.mem_cons_self hinit).bind fun a ha ↦
      ih ha fun a' b' hb' ha' ↦ hstep a' b' (List.mem_cons_of_mem b hb') ha'

/-- Division safety across `foldlList`. -/
lemma hasSafeExecFrom_foldlList {ι K α β : Type*} [Field K] [LinearOrder K] {xs : List β}
    {step : α → β → AlgProg ι K α} (init : α) (k : ℕ) (x : ι → K) (env : ℕ → K)
    (hsafe : ∀ a b k' env', b ∈ xs → k ≤ k' → (∀ j < k, env' j = env j) →
      (step a b).HasSafeExecFrom k' x env') :
    (foldlList xs step init).HasSafeExecFrom k x env := by
  induction xs generalizing init k env with
  | nil =>
    rw [foldlList_nil]
    exact (AlgProg.hasSafeExecFrom_ret k x env init).mpr trivial
  | cons b bs ih =>
    rw [foldlList_cons, AlgProg.hasSafeExecFrom_bind]
    refine ⟨hsafe init b k env List.mem_cons_self le_rfl (fun _ _ ↦ rfl), ?_⟩
    set r := (step init b).runAux x k env
    refine ih r.1 r.2.1 r.2.2 fun a b' k' env' hb' hk' henv' ↦
      hsafe a b' k' env' (List.mem_cons_of_mem b hb')
        ((AlgProg.le_runAux_reg _ x k env).trans hk') fun j hj ↦ ?_
    rw [henv' j (lt_of_lt_of_le hj (AlgProg.le_runAux_reg _ x k env)),
      AlgProg.runAux_env_eq_of_lt _ x k env hj]

/-- Algebraic program computing the inner product `∑ i : Fin n, a i * b i` and returning the
resulting operand. -/
@[expose] def dotProductProg {ι K : Type*} [Zero K] (n : ℕ) (a b : Fin n → AlgOperand ι K) :
    AlgProg ι K (AlgOperand ι K) :=
  forFin n (fun i acc ↦ (mulOp (a i) (b i)).bind fun prod ↦ addOp acc prod) (.const 0)

/-- Unfolding formula for `dotProductProg`. -/
lemma dotProductProg_def {ι K : Type*} [Zero K] (n : ℕ) (a b : Fin n → AlgOperand ι K) :
    dotProductProg n a b =
      forFin n (fun i acc ↦ (mulOp (a i) (b i)).bind fun prod ↦ addOp acc prod) (.const 0) :=
  rfl

/-- `dotProductProg n a b` has worst-case depth at most `2 * n`. -/
lemma hasDepthLe_dotProductProg {ι K : Type*} [Zero K] (n : ℕ) (a b : Fin n → AlgOperand ι K) :
    (dotProductProg n a b).HasDepthLe (2 * n) := by
  rw [dotProductProg_def, show 2 * n = n * (1 + 1) by omega]
  exact hasDepthLe_forFin (.const (0 : K)) fun i acc ↦
    (hasDepthLe_mulOp (a i) (b i)).bind fun prod ↦ hasDepthLe_addOp acc prod

/-- `dotProductProg` is division-safe from any register counter and environment. -/
lemma hasSafeExecFrom_dotProductProg {ι K : Type*} [Field K] [LinearOrder K] (n : ℕ)
    (a b : Fin n → AlgOperand ι K) (k : ℕ) (x : ι → K) (env : ℕ → K) :
    (dotProductProg n a b).HasSafeExecFrom k x env := by
  rw [dotProductProg_def]
  refine hasSafeExecFrom_forFin (AlgOperand.const (0 : K)) k x env fun i acc k' env' _ _ ↦ ?_
  rw [AlgProg.hasSafeExecFrom_bind]
  exact ⟨hasSafeExecFrom_mulOp _ _ _ _ _, hasSafeExecFrom_addOp _ _ _ _ _⟩

/-- `dotProductProg` is root division-safe on every input `x`. -/
@[simp]
lemma hasSafeExec_dotProductProg {ι K : Type*} [Field K] [LinearOrder K] (n : ℕ)
    (a b : Fin n → AlgOperand ι K) (x : ι → K) :
    (dotProductProg n a b).HasSafeExec x :=
  (AlgProg.hasSafeExec_iff).mpr (hasSafeExecFrom_dotProductProg n a b 0 x (fun _ ↦ 0))

private lemma forFin_dotStep_runAux {ι K : Type*} [Field K] [LinearOrder K] (n : ℕ)
    (a b : Fin n → AlgOperand ι K) (x : ι → K) (k : ℕ) (env : ℕ → K) (acc : AlgOperand ι K)
    (hacc : acc.ValidBelow k) (ha : ∀ i, (a i).ValidBelow k)
    (hb : ∀ i, (b i).ValidBelow k) :
    let r := (forFin n
      (fun i c ↦ (mulOp (a i) (b i)).bind fun prod ↦ addOp c prod) acc).runAux x k env
    r.1.ValidBelow r.2.1 ∧
      r.1.eval x r.2.2 = acc.eval x env + ∑ i : Fin n, (a i).eval x env * (b i).eval x env := by
  induction n generalizing k env acc with
  | zero =>
    simp only [forFin_zero, AlgProg.runAux_ret, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨hacc, trivial⟩
  | succ n ih =>
    simp only [forFin_succ, AlgProg.runAux_bind, runAux_mulOp, runAux_addOp]
    set env₁ := Function.update env k ((a 0).eval x env * (b 0).eval x env)
    set env₂ := Function.update env₁ (k + 1)
      (acc.eval x env₁ + (AlgOperand.var k : AlgOperand ι K).eval x env₁)
    have hacc₁ : acc.eval x env₁ = acc.eval x env :=
      AlgOperand.eval_update_of_validBelow hacc x env _
    have hvk : (AlgOperand.var k : AlgOperand ι K).eval x env₁ =
        (a 0).eval x env * (b 0).eval x env := by
      simp [env₁]
    have hvalid_acc' : (AlgOperand.var (k + 1) : AlgOperand ι K).ValidBelow (k + 2) := by simp
    have hvalid_a' : ∀ i : Fin n, (a i.succ).ValidBelow (k + 2) :=
      fun i ↦ (ha i.succ).mono (by omega)
    have hvalid_b' : ∀ i : Fin n, (b i.succ).ValidBelow (k + 2) :=
      fun i ↦ (hb i.succ).mono (by omega)
    obtain ⟨hv, heval⟩ := ih (fun i ↦ a i.succ) (fun i ↦ b i.succ) (k + 2) env₂
      (.var (k + 1)) hvalid_acc' hvalid_a' hvalid_b'
    refine ⟨hv, ?_⟩
    have henv₂_a : ∀ i : Fin n, (a i.succ).eval x env₂ = (a i.succ).eval x env := by
      intro i
      rw [AlgOperand.eval_update_of_validBelow ((ha i.succ).mono (by omega)),
        AlgOperand.eval_update_of_validBelow (ha i.succ)]
    have henv₂_b : ∀ i : Fin n, (b i.succ).eval x env₂ = (b i.succ).eval x env := by
      intro i
      rw [AlgOperand.eval_update_of_validBelow ((hb i.succ).mono (by omega)),
        AlgOperand.eval_update_of_validBelow (hb i.succ)]
    have hacc_val : (AlgOperand.var (k + 1) : AlgOperand ι K).eval x env₂ =
        acc.eval x env + (a 0).eval x env * (b 0).eval x env := by
      simp [env₂, hacc₁, hvk]
    rw [heval, hacc_val, Fin.sum_univ_succ]
    simp only [henv₂_a, henv₂_b, add_assoc]

/-- `dotProductProg n a b` returns a valid register operand evaluating to the inner product
`∑ i : Fin n, (a i).eval x env * (b i).eval x env`. -/
theorem dotProductProg_runAux {ι K : Type*} [Field K] [LinearOrder K] (n : ℕ)
    (a b : Fin n → AlgOperand ι K) (x : ι → K) (k : ℕ) (env : ℕ → K)
    (ha : ∀ i, (a i).ValidBelow k) (hb : ∀ i, (b i).ValidBelow k) :
    let r := (dotProductProg n a b).runAux x k env
    r.1.ValidBelow r.2.1 ∧
      r.1.eval x r.2.2 = ∑ i : Fin n, (a i).eval x env * (b i).eval x env := by
  rw [dotProductProg_def]
  have h := forFin_dotStep_runAux n a b x k env (.const 0)
    ((AlgOperand.validBelow_const k 0).mpr trivial) ha hb
  simpa using h

end LoopsAndDotProduct

end PaperLib.Computability
