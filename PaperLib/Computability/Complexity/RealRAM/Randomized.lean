module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProductMeasure

/-!
# Structured Randomized Real Random-Access Machines

This module formalizes a uniform, structurally terminating, provably measurable **Structured
Randomized Real-RAM** computational model over integer registers, real registers, integer-indexed
integer and real arrays, exact rational/integer constants, unit-cost exact arithmetic, bounded
loops, and uniform interval draws from a canonical i.i.d. $\mathrm{Uniform}[0, 1)$ stream.

## Main declarations

- **Syntax & memory**: `PaperLib.Computability.Complexity.RealRAM.IntExpr`,
  `PaperLib.Computability.Complexity.RealRAM.RealExpr`,
  `PaperLib.Computability.Complexity.RealRAM.BoolExpr`,
  `PaperLib.Computability.Complexity.RealRAM.RandStmt`,
  `PaperLib.Computability.Complexity.RealRAM.RandStmt.IsDeterministic`,
  `PaperLib.Computability.Complexity.RealRAM.RandMem`,
  `PaperLib.Computability.Complexity.RealRAM.RandMem.init`.
- **Operational semantics & cost**: `PaperLib.Computability.Complexity.RealRAM.evalInt`,
  `PaperLib.Computability.Complexity.RealRAM.evalReal`,
  `PaperLib.Computability.Complexity.RealRAM.evalBool`,
  `PaperLib.Computability.Complexity.RealRAM.execForLoop`,
  `PaperLib.Computability.Complexity.RealRAM.execWhileBounded`,
  `PaperLib.Computability.Complexity.RealRAM.execStmt`,
  `PaperLib.Computability.Complexity.RealRAM.steps_le_execStmt`,
  `PaperLib.Computability.Complexity.RealRAM.randIdx_le_execStmt`,
  `PaperLib.Computability.Complexity.RealRAM.execStmt_eq_of_isDeterministic`,
  `PaperLib.Computability.Complexity.RealRAM.execStmt_shift_stream`,
  `PaperLib.Computability.Complexity.RealRAM.execStmt_shift_stream_zero`.
- **Canonical i.i.d. stream & measurability**:
  `PaperLib.Computability.Complexity.RealRAM.unifUnitMeasure`,
  `PaperLib.Computability.Complexity.RealRAM.unifStreamMeasure`,
  `PaperLib.Computability.Complexity.RealRAM.measurePreserving_shift_unifStreamMeasure`,
  `PaperLib.Computability.Complexity.RealRAM.MeasurableMem`,
  `PaperLib.Computability.Complexity.RealRAM.measurableMem_execStmt`,
  `PaperLib.Computability.Complexity.RealRAM.measurable_execStmt_imem`,
  `PaperLib.Computability.Complexity.RealRAM.measurable_execStmt_rmem`,
  `PaperLib.Computability.Complexity.RealRAM.measurable_execStmt_iarr`,
  `PaperLib.Computability.Complexity.RealRAM.measurable_execStmt_rarr`,
  `PaperLib.Computability.Complexity.RealRAM.measurable_execStmt_randIdx`,
  `PaperLib.Computability.Complexity.RealRAM.measurable_execStmt_steps`.
- **Approximation & sampling predicates**:
  `PaperLib.Computability.Complexity.RealRAM.IsMulApprox`,
  `PaperLib.Computability.Complexity.RealRAM.IsRandMulApprox`,
  `PaperLib.Computability.Complexity.RealRAM.IsDistApprox` (reflexivity, symmetry, transitivity,
  monotonicity, and data-processing inequality).
- **Sampling witness**: `PaperLib.Computability.Complexity.RealRAM.sampleUnifIntervalProg`,
  `PaperLib.Computability.Complexity.RealRAM.map_execStmt_sampleUnifIntervalProg`,
  `PaperLib.Computability.Complexity.RealRAM.isDistApprox_sampleUnifIntervalProg`.

## References

- M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomized Algorithms and Probabilistic
  Analysis*, Cambridge University Press, 2005 (doi:10.1017/CBO9780511813603).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and
  Applications*, 3rd ed., Springer, 2008 (doi:10.1007/978-3-540-77974-2).
- J.-D. Boissonnat and M. Yvinec, *Algorithmic Geometry*, Cambridge University Press, 1998
  (doi:10.1017/CBO9781139172998).

## Axioms

All results in this module are proved under standard Lean axioms.
-/

open MeasureTheory
open scoped NNReal ENNReal

public section

namespace PaperLib.Computability.Complexity.RealRAM

/-! ### Section 1: Syntax and Machine Memory -/

/-- Integer-valued expressions in the structured randomized Real-RAM language. -/
inductive IntExpr : Type
  /-- Integer literal constant. -/
  | const (z : ℤ) : IntExpr
  /-- Value of integer register `k`. -/
  | var (k : ℕ) : IntExpr
  /-- Value of integer array `a` at integer index `idx`. -/
  | arr (a : ℕ) (idx : IntExpr) : IntExpr
  /-- Integer addition. -/
  | add (e₁ e₂ : IntExpr) : IntExpr
  /-- Integer subtraction. -/
  | sub (e₁ e₂ : IntExpr) : IntExpr
  /-- Integer multiplication. -/
  | mul (e₁ e₂ : IntExpr) : IntExpr
  /-- Integer division. -/
  | div (e₁ e₂ : IntExpr) : IntExpr
  /-- Integer remainder. -/
  | mod (e₁ e₂ : IntExpr) : IntExpr
  deriving Inhabited

/-- `IntExpr` is nontrivial, witnessed by distinct integer constants. -/
instance IntExpr.instNontrivial : Nontrivial IntExpr :=
  ⟨⟨.const 0, .const 1, by intro h; cases h⟩⟩

/-- Real-valued expressions built from rational constants, integer coercions, registers, arrays,
field operations, and square roots. -/
inductive RealExpr : Type
  /-- Rational literal constant. -/
  | qConst (q : ℚ) : RealExpr
  /-- Cast of an integer expression into `ℝ`. -/
  | ofInt (e : IntExpr) : RealExpr
  /-- Value of real register `k`. -/
  | var (k : ℕ) : RealExpr
  /-- Value of real array `a` at integer index `idx`. -/
  | arr (a : ℕ) (idx : IntExpr) : RealExpr
  /-- Real addition. -/
  | add (e₁ e₂ : RealExpr) : RealExpr
  /-- Real subtraction. -/
  | sub (e₁ e₂ : RealExpr) : RealExpr
  /-- Real multiplication. -/
  | mul (e₁ e₂ : RealExpr) : RealExpr
  /-- Real division. -/
  | div (e₁ e₂ : RealExpr) : RealExpr
  /-- Real square root. -/
  | sqrt (e : RealExpr) : RealExpr
  deriving Inhabited

/-- `RealExpr` is nontrivial, witnessed by distinct rational constants. -/
instance RealExpr.instNontrivial : Nontrivial RealExpr :=
  ⟨⟨.qConst 0, .qConst 1, by intro h; cases h⟩⟩

/-- Boolean guard expressions over integer equality/order and real order comparisons. -/
inductive BoolExpr : Type
  /-- Constant true guard. -/
  | bTrue : BoolExpr
  /-- Integer equality comparison. -/
  | iEq (a b : IntExpr) : BoolExpr
  /-- Strict integer inequality comparison. -/
  | iLt (a b : IntExpr) : BoolExpr
  /-- Strict real inequality comparison. -/
  | rLt (a b : RealExpr) : BoolExpr
  /-- Boolean negation. -/
  | not (b : BoolExpr) : BoolExpr
  /-- Boolean conjunction. -/
  | and (a b : BoolExpr) : BoolExpr
  deriving Inhabited

/-- `BoolExpr` is nontrivial, witnessed by `bTrue` and its negation. -/
instance BoolExpr.instNontrivial : Nontrivial BoolExpr :=
  ⟨⟨.bTrue, .not .bTrue, by intro h; cases h⟩⟩

/-- Structurally terminating statements of the structured randomized Real-RAM model. -/
inductive RandStmt : Type
  /-- No-op statement. -/
  | skip : RandStmt
  /-- Store integer expression `e` into integer register `dst`. -/
  | setI (dst : ℕ) (e : IntExpr) : RandStmt
  /-- Store the integer floor `⌊e⌋` into integer register `dst`. -/
  | setIFloor (dst : ℕ) (e : RealExpr) : RandStmt
  /-- Store real expression `e` into real register `dst`. -/
  | setR (dst : ℕ) (e : RealExpr) : RandStmt
  /-- Store integer expression `val` into integer array `a` at index `idx`. -/
  | setArrI (a : ℕ) (idx val : IntExpr) : RandStmt
  /-- Store real expression `val` into real array `a` at index `idx`. -/
  | setArrR (a : ℕ) (idx : IntExpr) (val : RealExpr) : RandStmt
  /-- Draw uniformly from `[lo, hi)` using the next coordinate of the random stream and write
  the result into real register `dst`. -/
  | sampleUnif (dst : ℕ) (lo hi : RealExpr) : RandStmt
  /-- Sequential composition of two statements. -/
  | seq (s₁ s₂ : RandStmt) : RandStmt
  /-- Conditional branch on `cond`. -/
  | ite (cond : BoolExpr) (s₁ s₂ : RandStmt) : RandStmt
  /-- Bounded counted loop assigning `imem idx := i` for `i = 0, ..., (bound).toNat - 1`. -/
  | forLoop (idx : ℕ) (bound : IntExpr) (body : RandStmt) : RandStmt
  /-- Bounded while loop running at most `(maxIter).toNat` iterations while `cond` holds. -/
  | whileBounded (maxIter : IntExpr) (cond : BoolExpr) (body : RandStmt) : RandStmt
  deriving Inhabited

/-- `RandStmt` is nontrivial, witnessed by `skip` and a register assignment. -/
instance RandStmt.instNontrivial : Nontrivial RandStmt :=
  ⟨⟨.skip, .setI 0 (.const 0), by intro h; cases h⟩⟩

/-- A statement is deterministic if it contains no `sampleUnif` instruction. -/
def RandStmt.IsDeterministic : RandStmt → Prop
  | .skip | .setI _ _ | .setIFloor _ _ | .setR _ _ | .setArrI _ _ _ | .setArrR _ _ _ => True
  | .sampleUnif _ _ _ => False
  | .seq s₁ s₂ | .ite _ s₁ s₂ => s₁.IsDeterministic ∧ s₂.IsDeterministic
  | .forLoop _ _ body | .whileBounded _ _ body => body.IsDeterministic

@[simp] theorem RandStmt.isDeterministic_skip : RandStmt.skip.IsDeterministic := by trivial

@[simp] theorem RandStmt.isDeterministic_setI (d : ℕ) (e : IntExpr) :
    (RandStmt.setI d e).IsDeterministic := by trivial

@[simp] theorem RandStmt.isDeterministic_setIFloor (d : ℕ) (e : RealExpr) :
    (RandStmt.setIFloor d e).IsDeterministic := by trivial

@[simp] theorem RandStmt.isDeterministic_setR (d : ℕ) (e : RealExpr) :
    (RandStmt.setR d e).IsDeterministic := by trivial

@[simp] theorem RandStmt.isDeterministic_setArrI (a : ℕ) (idx val : IntExpr) :
    (RandStmt.setArrI a idx val).IsDeterministic := by trivial

@[simp] theorem RandStmt.isDeterministic_setArrR (a : ℕ) (idx : IntExpr) (val : RealExpr) :
    (RandStmt.setArrR a idx val).IsDeterministic := by trivial

@[simp] theorem RandStmt.isDeterministic_sampleUnif (d : ℕ) (lo hi : RealExpr) :
    ¬ (RandStmt.sampleUnif d lo hi).IsDeterministic := by intro h; exact h

@[simp] theorem RandStmt.isDeterministic_seq (s₁ s₂ : RandStmt) :
    (RandStmt.seq s₁ s₂).IsDeterministic ↔ s₁.IsDeterministic ∧ s₂.IsDeterministic := by rfl

@[simp] theorem RandStmt.isDeterministic_ite (c : BoolExpr) (s₁ s₂ : RandStmt) :
    (RandStmt.ite c s₁ s₂).IsDeterministic ↔ s₁.IsDeterministic ∧ s₂.IsDeterministic := by rfl

@[simp] theorem RandStmt.isDeterministic_forLoop (idx : ℕ) (b : IntExpr) (body : RandStmt) :
    (RandStmt.forLoop idx b body).IsDeterministic ↔ body.IsDeterministic := by rfl

@[simp] theorem RandStmt.isDeterministic_whileBounded (m : IntExpr) (c : BoolExpr)
    (body : RandStmt) :
    (RandStmt.whileBounded m c body).IsDeterministic ↔ body.IsDeterministic := by rfl

/-- Memory configuration of a structured randomized Real-RAM. -/
@[ext]
structure RandMem : Type where
  /-- Integer register bank. -/
  imem : ℕ → ℤ
  /-- Real register bank. -/
  rmem : ℕ → ℝ
  /-- Integer-indexed integer arrays. -/
  iarr : ℕ → ℤ → ℤ
  /-- Integer-indexed real arrays. -/
  rarr : ℕ → ℤ → ℝ
  /-- Index of the next unconsumed coordinate in the random stream. -/
  randIdx : ℕ
  /-- Cumulative number of unit-cost operations executed. -/
  steps : ℕ

section RandMemAPI
variable (imem : ℕ → ℤ) (rmem : ℕ → ℝ) (iarr : ℕ → ℤ → ℤ) (rarr : ℕ → ℤ → ℝ)

/-- Initial memory configuration with `randIdx = 0` and `steps = 0`. -/
def RandMem.init : RandMem := ⟨imem, rmem, iarr, rarr, 0, 0⟩

/-- Definitional expansion of `RandMem.init`. -/
theorem RandMem.init_def : RandMem.init imem rmem iarr rarr = ⟨imem, rmem, iarr, rarr, 0, 0⟩ := by
  rfl

@[simp] theorem RandMem.init_imem : (RandMem.init imem rmem iarr rarr).imem = imem := by rfl

@[simp] theorem RandMem.init_rmem : (RandMem.init imem rmem iarr rarr).rmem = rmem := by rfl

@[simp] theorem RandMem.init_iarr : (RandMem.init imem rmem iarr rarr).iarr = iarr := by rfl

@[simp] theorem RandMem.init_rarr : (RandMem.init imem rmem iarr rarr).rarr = rarr := by rfl

@[simp] theorem RandMem.init_randIdx : (RandMem.init imem rmem iarr rarr).randIdx = 0 := by rfl

@[simp] theorem RandMem.init_steps : (RandMem.init imem rmem iarr rarr).steps = 0 := by rfl

end RandMemAPI

/-- Default zero-initialized memory configuration. -/
instance RandMem.instInhabited : Inhabited RandMem :=
  ⟨RandMem.init (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)⟩

/-- `RandMem` is nontrivial, witnessed by memories with distinct step counts. -/
instance RandMem.instNontrivial : Nontrivial RandMem :=
  ⟨⟨(default : RandMem), { (default : RandMem) with steps := 1 }, by
    intro h; exact absurd (congrArg RandMem.steps h) (by simp [default])⟩⟩

/-! ### Section 2: Operational Semantics and Exact Step Cost -/

/-- Evaluate an integer expression in memory `m`. -/
def evalInt : IntExpr → RandMem → ℤ
  | .const z, _ => z
  | .var k, m => m.imem k
  | .arr a idx, m => m.iarr a (evalInt idx m)
  | .add e₁ e₂, m => evalInt e₁ m + evalInt e₂ m
  | .sub e₁ e₂, m => evalInt e₁ m - evalInt e₂ m
  | .mul e₁ e₂, m => evalInt e₁ m * evalInt e₂ m
  | .div e₁ e₂, m => evalInt e₁ m / evalInt e₂ m
  | .mod e₁ e₂, m => evalInt e₁ m % evalInt e₂ m

@[simp] theorem evalInt_const (z : ℤ) (m : RandMem) : evalInt (.const z) m = z := by rfl

@[simp] theorem evalInt_var (k : ℕ) (m : RandMem) : evalInt (.var k) m = m.imem k := by rfl

@[simp] theorem evalInt_arr (a : ℕ) (idx : IntExpr) (m : RandMem) :
    evalInt (.arr a idx) m = m.iarr a (evalInt idx m) := by rfl

@[simp] theorem evalInt_add (e₁ e₂ : IntExpr) (m : RandMem) :
    evalInt (.add e₁ e₂) m = evalInt e₁ m + evalInt e₂ m := by rfl

@[simp] theorem evalInt_sub (e₁ e₂ : IntExpr) (m : RandMem) :
    evalInt (.sub e₁ e₂) m = evalInt e₁ m - evalInt e₂ m := by rfl

@[simp] theorem evalInt_mul (e₁ e₂ : IntExpr) (m : RandMem) :
    evalInt (.mul e₁ e₂) m = evalInt e₁ m * evalInt e₂ m := by rfl

@[simp] theorem evalInt_div (e₁ e₂ : IntExpr) (m : RandMem) :
    evalInt (.div e₁ e₂) m = evalInt e₁ m / evalInt e₂ m := by rfl

@[simp] theorem evalInt_mod (e₁ e₂ : IntExpr) (m : RandMem) :
    evalInt (.mod e₁ e₂) m = evalInt e₁ m % evalInt e₂ m := by rfl

/-- Integer expression evaluation is independent of `randIdx`. -/
@[simp] theorem evalInt_with_randIdx (e : IntExpr) (m : RandMem) (r : ℕ) :
    evalInt e { m with randIdx := r } = evalInt e m := by induction e <;> simp [*]

/-- Integer expression evaluation is independent of `steps`. -/
@[simp] theorem evalInt_with_steps (e : IntExpr) (m : RandMem) (s : ℕ) :
    evalInt e { m with steps := s } = evalInt e m := by induction e <;> simp [*]

/-- Evaluate a real expression in memory `m`. -/
noncomputable def evalReal : RealExpr → RandMem → ℝ
  | .qConst q, _ => (q : ℝ)
  | .ofInt e, m => (evalInt e m : ℝ)
  | .var k, m => m.rmem k
  | .arr a idx, m => m.rarr a (evalInt idx m)
  | .add e₁ e₂, m => evalReal e₁ m + evalReal e₂ m
  | .sub e₁ e₂, m => evalReal e₁ m - evalReal e₂ m
  | .mul e₁ e₂, m => evalReal e₁ m * evalReal e₂ m
  | .div e₁ e₂, m => evalReal e₁ m / evalReal e₂ m
  | .sqrt e, m => Real.sqrt (evalReal e m)

@[simp] theorem evalReal_qConst (q : ℚ) (m : RandMem) : evalReal (.qConst q) m = (q : ℝ) := by rfl

@[simp] theorem evalReal_ofInt (e : IntExpr) (m : RandMem) :
    evalReal (.ofInt e) m = (evalInt e m : ℝ) := by rfl

@[simp] theorem evalReal_var (k : ℕ) (m : RandMem) : evalReal (.var k) m = m.rmem k := by rfl

@[simp] theorem evalReal_arr (a : ℕ) (idx : IntExpr) (m : RandMem) :
    evalReal (.arr a idx) m = m.rarr a (evalInt idx m) := by rfl

@[simp] theorem evalReal_add (e₁ e₂ : RealExpr) (m : RandMem) :
    evalReal (.add e₁ e₂) m = evalReal e₁ m + evalReal e₂ m := by rfl

@[simp] theorem evalReal_sub (e₁ e₂ : RealExpr) (m : RandMem) :
    evalReal (.sub e₁ e₂) m = evalReal e₁ m - evalReal e₂ m := by rfl

@[simp] theorem evalReal_mul (e₁ e₂ : RealExpr) (m : RandMem) :
    evalReal (.mul e₁ e₂) m = evalReal e₁ m * evalReal e₂ m := by rfl

@[simp] theorem evalReal_div (e₁ e₂ : RealExpr) (m : RandMem) :
    evalReal (.div e₁ e₂) m = evalReal e₁ m / evalReal e₂ m := by rfl

@[simp] theorem evalReal_sqrt (e : RealExpr) (m : RandMem) :
    evalReal (.sqrt e) m = Real.sqrt (evalReal e m) := by rfl

/-- Real expression evaluation is independent of `randIdx`. -/
@[simp] theorem evalReal_with_randIdx (e : RealExpr) (m : RandMem) (r : ℕ) :
    evalReal e { m with randIdx := r } = evalReal e m := by induction e <;> simp [*]

/-- Real expression evaluation is independent of `steps`. -/
@[simp] theorem evalReal_with_steps (e : RealExpr) (m : RandMem) (s : ℕ) :
    evalReal e { m with steps := s } = evalReal e m := by induction e <;> simp [*]

/-- Evaluate a boolean guard expression in memory `m`. -/
noncomputable def evalBool : BoolExpr → RandMem → Bool
  | .bTrue, _ => true
  | .iEq a b, m => decide (evalInt a m = evalInt b m)
  | .iLt a b, m => decide (evalInt a m < evalInt b m)
  | .rLt a b, m => @decide (evalReal a m < evalReal b m) (Classical.propDecidable _)
  | .not b, m => !(evalBool b m)
  | .and a b, m => evalBool a m && evalBool b m

@[simp] theorem evalBool_bTrue (m : RandMem) : evalBool .bTrue m = true := by rfl

@[simp] theorem evalBool_iEq (a b : IntExpr) (m : RandMem) :
    evalBool (.iEq a b) m = decide (evalInt a m = evalInt b m) := by rfl

@[simp] theorem evalBool_iLt (a b : IntExpr) (m : RandMem) :
    evalBool (.iLt a b) m = decide (evalInt a m < evalInt b m) := by rfl

@[simp] theorem evalBool_rLt (a b : RealExpr) (m : RandMem) :
    evalBool (.rLt a b) m = @decide (evalReal a m < evalReal b m) (Classical.propDecidable _) := by
  rfl

@[simp] theorem evalBool_not (b : BoolExpr) (m : RandMem) :
    evalBool (.not b) m = !(evalBool b m) := by rfl

@[simp] theorem evalBool_and (a b : BoolExpr) (m : RandMem) :
    evalBool (.and a b) m = (evalBool a m && evalBool b m) := by rfl

/-- Boolean expression evaluation is independent of `randIdx`. -/
@[simp] theorem evalBool_with_randIdx (b : BoolExpr) (m : RandMem) (r : ℕ) :
    evalBool b { m with randIdx := r } = evalBool b m := by induction b <;> simp [*]

/-- Boolean expression evaluation is independent of `steps`. -/
@[simp] theorem evalBool_with_steps (b : BoolExpr) (m : RandMem) (s : ℕ) :
    evalBool b { m with steps := s } = evalBool b m := by induction b <;> simp [*]

/-- Execute `count` iterations of a counted loop starting at counter `cur`, setting
`imem idx := (cur + j : ℤ)` and charging one step before each application of `step`. -/
def execForLoop (step : RandMem → RandMem) (idx : ℕ) : ℕ → ℕ → RandMem → RandMem
  | 0, _, m => m
  | k + 1, cur, m =>
    execForLoop step idx k (cur + 1)
      (step { m with imem := Function.update m.imem idx (cur : ℤ), steps := m.steps + 1 })

@[simp] theorem execForLoop_zero (step : RandMem → RandMem) (idx cur : ℕ) (m : RandMem) :
    execForLoop step idx 0 cur m = m := by rfl

@[simp] theorem execForLoop_succ (step : RandMem → RandMem) (idx k cur : ℕ) (m : RandMem) :
    execForLoop step idx (k + 1) cur m =
      execForLoop step idx k (cur + 1)
        (step { m with imem := Function.update m.imem idx (cur : ℤ), steps := m.steps + 1 }) := by
  rfl

/-- Splitting a counted loop of length `a + b` into two consecutive counted loops. -/
theorem execForLoop_add (step : RandMem → RandMem) (idx a b cur : ℕ) (m : RandMem) :
    execForLoop step idx (a + b) cur m =
      execForLoop step idx b (cur + a) (execForLoop step idx a cur m) := by
  induction a generalizing cur m with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, execForLoop_succ, execForLoop_succ, ih]
    congr 1; omega

/-- Executing `n + 1` counted-loop iterations equals `n` iterations followed by iteration `n`. -/
theorem execForLoop_succ_right (step : RandMem → RandMem) (idx n : ℕ) (m : RandMem) :
    execForLoop step idx (n + 1) 0 m =
      let m' := execForLoop step idx n 0 m
      step { m' with imem := Function.update m'.imem idx (n : ℤ), steps := m'.steps + 1 } := by
  rw [execForLoop_add]; simp

/-- Execute at most `fuel` iterations of a bounded while loop, charging one step per guard
evaluation before each application of `step`. -/
noncomputable def execWhileBounded (cond : BoolExpr) (step : RandMem → RandMem) :
    ℕ → RandMem → RandMem
  | 0, m => m
  | k + 1, m =>
    let m' := { m with steps := m.steps + 1 }
    if evalBool cond m' then execWhileBounded cond step k (step m') else m'

@[simp] theorem execWhileBounded_zero (cond : BoolExpr) (step : RandMem → RandMem) (m : RandMem) :
    execWhileBounded cond step 0 m = m := by rfl

@[simp] theorem execWhileBounded_succ (cond : BoolExpr) (step : RandMem → RandMem) (k : ℕ)
    (m : RandMem) :
    execWhileBounded cond step (k + 1) m =
      let m' := { m with steps := m.steps + 1 }
      if evalBool cond m' then execWhileBounded cond step k (step m') else m' := by rfl

/-- Big-step operational semantics of a structured randomized Real-RAM statement `s` starting from
memory `m` with random stream `ω : ℕ → ℝ`. -/
noncomputable def execStmt : RandStmt → RandMem → (ℕ → ℝ) → RandMem
  | .skip, m, _ => m
  | .setI dst e, m, _ =>
    { m with imem := Function.update m.imem dst (evalInt e m), steps := m.steps + 1 }
  | .setIFloor dst e, m, _ =>
    { m with imem := Function.update m.imem dst ⌊evalReal e m⌋, steps := m.steps + 1 }
  | .setR dst e, m, _ =>
    { m with rmem := Function.update m.rmem dst (evalReal e m), steps := m.steps + 1 }
  | .setArrI a idx val, m, _ =>
    { m with
        iarr := Function.update m.iarr a
          (Function.update (m.iarr a) (evalInt idx m) (evalInt val m)),
        steps := m.steps + 1 }
  | .setArrR a idx val, m, _ =>
    { m with
        rarr := Function.update m.rarr a
          (Function.update (m.rarr a) (evalInt idx m) (evalReal val m)),
        steps := m.steps + 1 }
  | .sampleUnif dst lo hi, m, ω =>
    let loV := evalReal lo m
    let hiV := evalReal hi m
    { m with
        rmem := Function.update m.rmem dst (loV + (hiV - loV) * ω m.randIdx),
        randIdx := m.randIdx + 1,
        steps := m.steps + 1 }
  | .seq s₁ s₂, m, ω => execStmt s₂ (execStmt s₁ m ω) ω
  | .ite cond s₁ s₂, m, ω =>
    let m' := { m with steps := m.steps + 1 }
    if evalBool cond m' then execStmt s₁ m' ω else execStmt s₂ m' ω
  | .forLoop idx bound body, m, ω =>
    execForLoop (fun m' ↦ execStmt body m' ω) idx (evalInt bound m).toNat 0
      { m with steps := m.steps + 1 }
  | .whileBounded maxIter cond body, m, ω =>
    execWhileBounded cond (fun m' ↦ execStmt body m' ω) (evalInt maxIter m).toNat
      { m with steps := m.steps + 1 }

@[simp] theorem execStmt_skip (m : RandMem) (ω : ℕ → ℝ) : execStmt .skip m ω = m := by rfl

@[simp] theorem execStmt_setI (dst : ℕ) (e : IntExpr) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.setI dst e) m ω =
      { m with imem := Function.update m.imem dst (evalInt e m), steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_setIFloor (dst : ℕ) (e : RealExpr) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.setIFloor dst e) m ω =
      { m with imem := Function.update m.imem dst ⌊evalReal e m⌋, steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_setR (dst : ℕ) (e : RealExpr) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.setR dst e) m ω =
      { m with rmem := Function.update m.rmem dst (evalReal e m), steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_setArrI (a : ℕ) (idx val : IntExpr) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.setArrI a idx val) m ω =
      { m with
          iarr := Function.update m.iarr a
            (Function.update (m.iarr a) (evalInt idx m) (evalInt val m)),
          steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_setArrR (a : ℕ) (idx : IntExpr) (val : RealExpr) (m : RandMem)
    (ω : ℕ → ℝ) :
    execStmt (.setArrR a idx val) m ω =
      { m with
          rarr := Function.update m.rarr a
            (Function.update (m.rarr a) (evalInt idx m) (evalReal val m)),
          steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_sampleUnif (dst : ℕ) (lo hi : RealExpr) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.sampleUnif dst lo hi) m ω =
      { m with
          rmem := Function.update m.rmem dst
            (evalReal lo m + (evalReal hi m - evalReal lo m) * ω m.randIdx),
          randIdx := m.randIdx + 1, steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_seq (s₁ s₂ : RandStmt) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.seq s₁ s₂) m ω = execStmt s₂ (execStmt s₁ m ω) ω := by rfl

@[simp] theorem execStmt_ite (cond : BoolExpr) (s₁ s₂ : RandStmt) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.ite cond s₁ s₂) m ω =
      if evalBool cond m then execStmt s₁ { m with steps := m.steps + 1 } ω
      else execStmt s₂ { m with steps := m.steps + 1 } ω := by
  simp [execStmt]

@[simp] theorem execStmt_forLoop (idx : ℕ) (bound : IntExpr) (body : RandStmt) (m : RandMem)
    (ω : ℕ → ℝ) :
    execStmt (.forLoop idx bound body) m ω =
      execForLoop (fun m' ↦ execStmt body m' ω) idx (evalInt bound m).toNat 0
        { m with steps := m.steps + 1 } := by rfl

@[simp] theorem execStmt_whileBounded (maxIter : IntExpr) (cond : BoolExpr) (body : RandStmt)
    (m : RandMem) (ω : ℕ → ℝ) :
    execStmt (.whileBounded maxIter cond body) m ω =
      execWhileBounded cond (fun m' ↦ execStmt body m' ω) (evalInt maxIter m).toNat
        { m with steps := m.steps + 1 } := by rfl

private theorem steps_le_execForLoop {step : RandMem → RandMem}
    (hstep : ∀ m, m.steps ≤ (step m).steps) (idx k cur : ℕ) (m : RandMem) :
    m.steps ≤ (execForLoop step idx k cur m).steps := by
  induction k generalizing cur m with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [execForLoop_succ]
    let m' : RandMem :=
      { m with imem := Function.update m.imem idx (cur : ℤ), steps := m.steps + 1 }
    exact le_trans (Nat.le_succ m.steps) (le_trans (hstep m') (ih (cur + 1) (step m')))

private theorem steps_le_execWhileBounded {cond : BoolExpr} {step : RandMem → RandMem}
    (hstep : ∀ m, m.steps ≤ (step m).steps) (k : ℕ) (m : RandMem) :
    m.steps ≤ (execWhileBounded cond step k m).steps := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [execWhileBounded_succ]
    split_ifs
    · let m' : RandMem := { m with steps := m.steps + 1 }
      exact le_trans (Nat.le_succ m.steps) (le_trans (hstep m') (ih (step m')))
    · exact Nat.le_succ _

/-- Execution never decreases the step counter. -/
theorem steps_le_execStmt (s : RandStmt) (m : RandMem) (ω : ℕ → ℝ) :
    m.steps ≤ (execStmt s m ω).steps := by
  induction s generalizing m with
  | skip => exact le_rfl
  | setI _ _ | setIFloor _ _ | setR _ _ | setArrI _ _ _ | setArrR _ _ _ | sampleUnif _ _ _ =>
    exact Nat.le_succ _
  | seq _ _ ih₁ ih₂ => exact le_trans (ih₁ m) (ih₂ _)
  | ite _ _ _ ih₁ ih₂ =>
    simp only [execStmt_ite]
    split_ifs
    · exact le_trans (Nat.le_succ m.steps) (ih₁ { m with steps := m.steps + 1 })
    · exact le_trans (Nat.le_succ m.steps) (ih₂ { m with steps := m.steps + 1 })
  | forLoop idx bound _ ih =>
    simp only [execStmt_forLoop]
    exact le_trans (Nat.le_succ m.steps)
      (steps_le_execForLoop ih idx (evalInt bound m).toNat 0 { m with steps := m.steps + 1 })
  | whileBounded maxIter cond _ ih =>
    simp only [execStmt_whileBounded]
    exact le_trans (Nat.le_succ m.steps)
      (steps_le_execWhileBounded (cond := cond) ih (evalInt maxIter m).toNat
        { m with steps := m.steps + 1 })

private theorem randIdx_le_execForLoop {step : RandMem → RandMem}
    (hstep : ∀ m, m.randIdx ≤ (step m).randIdx) (idx k cur : ℕ) (m : RandMem) :
    m.randIdx ≤ (execForLoop step idx k cur m).randIdx := by
  induction k generalizing cur m with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [execForLoop_succ]
    have h1 := hstep { m with imem := Function.update m.imem idx (cur : ℤ), steps := m.steps + 1 }
    exact le_trans h1 (ih (cur + 1) _)

private theorem randIdx_le_execWhileBounded {cond : BoolExpr} {step : RandMem → RandMem}
    (hstep : ∀ m, m.randIdx ≤ (step m).randIdx) (k : ℕ) (m : RandMem) :
    m.randIdx ≤ (execWhileBounded cond step k m).randIdx := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [execWhileBounded_succ]
    split_ifs
    · have h1 := hstep { m with steps := m.steps + 1 }
      exact le_trans h1 (ih _)
    · exact le_rfl

/-- Execution never decreases the random-stream index. -/
theorem randIdx_le_execStmt (s : RandStmt) (m : RandMem) (ω : ℕ → ℝ) :
    m.randIdx ≤ (execStmt s m ω).randIdx := by
  induction s generalizing m with
  | skip | setI _ _ | setIFloor _ _ | setR _ _ | setArrI _ _ _ | setArrR _ _ _ => exact le_rfl
  | sampleUnif _ _ _ => exact Nat.le_succ _
  | seq _ _ ih₁ ih₂ => exact le_trans (ih₁ m) (ih₂ _)
  | ite _ _ _ ih₁ ih₂ =>
    simp only [execStmt_ite]
    split_ifs
    · exact ih₁ { m with steps := m.steps + 1 }
    · exact ih₂ { m with steps := m.steps + 1 }
  | forLoop idx bound body ih =>
    simp only [execStmt_forLoop]
    exact randIdx_le_execForLoop ih idx (evalInt bound m).toNat 0 { m with steps := m.steps + 1 }
  | whileBounded maxIter cond body ih =>
    simp only [execStmt_whileBounded]
    exact randIdx_le_execWhileBounded (cond := cond) ih (evalInt maxIter m).toNat
      { m with steps := m.steps + 1 }

private theorem execForLoop_congr {step₁ step₂ : RandMem → RandMem}
    (h : ∀ m, step₁ m = step₂ m) (idx k cur : ℕ) (m : RandMem) :
    execForLoop step₁ idx k cur m = execForLoop step₂ idx k cur m := by
  induction k generalizing cur m with
  | zero => rfl
  | succ k ih => simp only [execForLoop_succ, h]; exact ih _ _

private theorem execWhileBounded_congr {cond : BoolExpr} {step₁ step₂ : RandMem → RandMem}
    (h : ∀ m, step₁ m = step₂ m) (k : ℕ) (m : RandMem) :
    execWhileBounded cond step₁ k m = execWhileBounded cond step₂ k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [execWhileBounded_succ]
    split_ifs
    · rw [h]; exact ih _
    · rfl

/-- Deterministic statements produce identical output memories on any two random streams. -/
theorem execStmt_eq_of_isDeterministic {s : RandStmt} (hs : s.IsDeterministic) (m : RandMem)
    (ω₁ ω₂ : ℕ → ℝ) : execStmt s m ω₁ = execStmt s m ω₂ := by
  induction s generalizing m with
  | skip | setI _ _ | setIFloor _ _ | setR _ _ | setArrI _ _ _ | setArrR _ _ _ => rfl
  | sampleUnif _ _ _ => exact False.elim hs
  | seq _ _ ih₁ ih₂ =>
    simp only [RandStmt.isDeterministic_seq] at hs
    simp only [execStmt_seq, ih₁ hs.1, ih₂ hs.2]
  | ite _ _ _ ih₁ ih₂ =>
    simp only [RandStmt.isDeterministic_ite] at hs
    simp only [execStmt_ite]
    split_ifs
    · exact ih₁ hs.1 _
    · exact ih₂ hs.2 _
  | forLoop idx _ _ ih =>
    simp only [RandStmt.isDeterministic_forLoop] at hs
    simp only [execStmt_forLoop]
    exact execForLoop_congr (fun m' ↦ ih hs m') idx _ 0 _
  | whileBounded _ _ _ ih =>
    simp only [RandStmt.isDeterministic_whileBounded] at hs
    simp only [execStmt_whileBounded]
    exact execWhileBounded_congr (fun m' ↦ ih hs m') _ _

private theorem execForLoop_shift {step₁ step₂ : RandMem → RandMem} (r : ℕ)
    (h : ∀ m, step₁ { m with randIdx := r + m.randIdx } =
      { step₂ m with randIdx := r + (step₂ m).randIdx }) (idx k cur : ℕ) (m : RandMem) :
    execForLoop step₁ idx k cur { m with randIdx := r + m.randIdx } =
      { execForLoop step₂ idx k cur m with
          randIdx := r + (execForLoop step₂ idx k cur m).randIdx } := by
  induction k generalizing cur m with
  | zero => rfl
  | succ k ih =>
    simp only [execForLoop_succ]
    have hstep := h { m with imem := Function.update m.imem idx (cur : ℤ), steps := m.steps + 1 }
    simpa [hstep] using ih (cur + 1) _

private theorem execWhileBounded_shift {cond : BoolExpr} {step₁ step₂ : RandMem → RandMem}
    (r : ℕ) (h : ∀ m, step₁ { m with randIdx := r + m.randIdx } =
      { step₂ m with randIdx := r + (step₂ m).randIdx }) (k : ℕ) (m : RandMem) :
    execWhileBounded cond step₁ k { m with randIdx := r + m.randIdx } =
      { execWhileBounded cond step₂ k m with
          randIdx := r + (execWhileBounded cond step₂ k m).randIdx } := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [execWhileBounded_succ, evalBool_with_steps]
    have hcond : evalBool cond { m with randIdx := r + m.randIdx, steps := m.steps + 1 } =
        evalBool cond m := by
      have h1 := evalBool_with_steps cond { m with randIdx := r + m.randIdx } (m.steps + 1)
      have h2 := evalBool_with_randIdx cond m (r + m.randIdx)
      exact h1.trans h2
    rw [hcond]
    split_ifs
    · have hstep := h { m with steps := m.steps + 1 }
      simpa [hstep] using ih (step₂ { m with steps := m.steps + 1 })
    · simp

/-- Stream-shift invariance of execution: shifting the initial `randIdx` by `r` gives the same
register, array, and step state as executing on `fun k ↦ ω (r + k)` and shifting `randIdx`. -/
theorem execStmt_shift_stream (s : RandStmt) (m : RandMem) (ω : ℕ → ℝ) (r : ℕ) :
    execStmt s { m with randIdx := r + m.randIdx } ω =
      { execStmt s m (fun k ↦ ω (r + k)) with
          randIdx := r + (execStmt s m (fun k ↦ ω (r + k))).randIdx } := by
  induction s generalizing m with
  | skip => rfl
  | setI _ _ | setIFloor _ _ | setR _ _ | setArrI _ _ _ | setArrR _ _ _ => simp
  | sampleUnif _ _ _ => simp [Nat.add_assoc]
  | seq _ _ ih₁ ih₂ => simp only [execStmt_seq, ih₁, ih₂]
  | ite _ _ _ ih₁ ih₂ =>
    simp only [execStmt_ite, evalBool_with_randIdx]
    split_ifs
    · exact ih₁ { m with steps := m.steps + 1 }
    · exact ih₂ { m with steps := m.steps + 1 }
  | forLoop idx _ _ ih =>
    simp only [execStmt_forLoop, evalInt_with_randIdx]
    exact execForLoop_shift r ih idx _ 0 { m with steps := m.steps + 1 }
  | whileBounded _ _ _ ih =>
    simp only [execStmt_whileBounded, evalInt_with_randIdx]
    exact execWhileBounded_shift r ih _ { m with steps := m.steps + 1 }

/-- Executing from `m` with stream `ω` agrees in registers, arrays, and steps with resetting
`randIdx` to `0` and shifting the stream by `m.randIdx`. -/
theorem execStmt_shift_stream_zero (s : RandStmt) (m : RandMem) (ω : ℕ → ℝ) :
    execStmt s m ω =
      { execStmt s { m with randIdx := 0 } (fun k ↦ ω (m.randIdx + k)) with
          randIdx := m.randIdx +
            (execStmt s { m with randIdx := 0 } (fun k ↦ ω (m.randIdx + k))).randIdx } := by
  simpa using execStmt_shift_stream s { m with randIdx := 0 } ω m.randIdx

/-! ### Section 3: Canonical i.i.d. `Uniform[0, 1)` Stream and Measurability -/

/-- Canonical Lebesgue uniform probability measure on `[0, 1)`. -/
noncomputable def unifUnitMeasure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional expansion of `unifUnitMeasure`. -/
theorem unifUnitMeasure_def : unifUnitMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by rfl

/-- `unifUnitMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnifUnitMeasure : IsProbabilityMeasure unifUnitMeasure :=
  ⟨by simp [unifUnitMeasure, Real.volume_Ico]⟩

/-- Canonical infinite product probability measure of i.i.d. `Uniform[0, 1)` draws on `ℕ → ℝ`. -/
noncomputable def unifStreamMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unifUnitMeasure)

/-- Definitional expansion of `unifStreamMeasure`. -/
theorem unifStreamMeasure_def :
    unifStreamMeasure = Measure.infinitePi (fun _ : ℕ ↦ unifUnitMeasure) := by rfl

/-- `unifStreamMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureUnifStreamMeasure : IsProbabilityMeasure unifStreamMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ unifUnitMeasure)))

/-- Shifting the i.i.d. `Uniform[0, 1)` stream by `r` coordinates preserves `unifStreamMeasure`. -/
theorem measurePreserving_shift_unifStreamMeasure (r : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ fun k ↦ ω (r + k)) unifStreamMeasure unifStreamMeasure := by
  have hmeas : Measurable (fun ω : ℕ → ℝ ↦ fun k ↦ ω (r + k)) :=
    measurable_pi_iff.mpr (fun k ↦ measurable_pi_apply (r + k))
  refine ⟨hmeas, ?_⟩
  rw [unifStreamMeasure_def]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet (fun i _ ↦ ht i))]
  let emb : ℕ ↪ ℕ := ⟨(r + ·), add_right_injective r⟩
  have hpre : (fun ω : ℕ → ℝ ↦ fun k ↦ ω (r + k)) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.map emb)) (fun j ↦ t (j - r)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
    exact ⟨fun h j ⟨k, hk, hkj⟩ ↦ by subst hkj; simpa [emb] using h k hk,
      fun h k hk ↦ by simpa [emb] using h (r + k) ⟨k, hk, rfl⟩⟩
  rw [hpre, Measure.infinitePi_pi (μ := fun _ ↦ unifUnitMeasure) (fun j _ ↦ ht (j - r)),
    Finset.prod_map]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  dsimp [emb]
  rw [Nat.add_sub_cancel_left]

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coordinatewise measurability of a memory-valued function `f : Ω → RandMem`. -/
def MeasurableMem (f : Ω → RandMem) : Prop :=
  (∀ k, Measurable (fun ω ↦ (f ω).imem k)) ∧
  (∀ k, Measurable (fun ω ↦ (f ω).rmem k)) ∧
  (∀ a j, Measurable (fun ω ↦ (f ω).iarr a j)) ∧
  (∀ a j, Measurable (fun ω ↦ (f ω).rarr a j)) ∧
  Measurable (fun ω ↦ (f ω).randIdx) ∧
  Measurable (fun ω ↦ (f ω).steps)

/-- Definitional expansion of `MeasurableMem`. -/
theorem measurableMem_iff {f : Ω → RandMem} :
    MeasurableMem f ↔
      (∀ k, Measurable (fun ω ↦ (f ω).imem k)) ∧
      (∀ k, Measurable (fun ω ↦ (f ω).rmem k)) ∧
      (∀ a j, Measurable (fun ω ↦ (f ω).iarr a j)) ∧
      (∀ a j, Measurable (fun ω ↦ (f ω).rarr a j)) ∧
      Measurable (fun ω ↦ (f ω).randIdx) ∧
      Measurable (fun ω ↦ (f ω).steps) := by rfl

/-- Constant memory functions are measurable. -/
theorem measurableMem_const (m : RandMem) : MeasurableMem (fun _ : Ω ↦ m) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ _ ↦ measurable_const,
    fun _ _ ↦ measurable_const, measurable_const, measurable_const⟩

private theorem measurable_apply_countable {ι β : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace β] {g : Ω → ι} (hg : Measurable g)
    {H : ι → Ω → β} (hH : ∀ i, Measurable (H i)) : Measurable (fun ω ↦ H (g ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ H (g ω) ω) ⁻¹' s = ⋃ i : ι, (g ⁻¹' {i}) ∩ (H i ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨g ω, rfl, h⟩, fun ⟨_, hi, h⟩ ↦ hi ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion (fun i ↦ (hg (measurableSet_singleton i)).inter (hH i hs))

private theorem measurable_intFloor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s =
      ⋃ z : ℤ, ⋃ (_ : z ∈ s), Set.Ico (z : ℝ) (z + 1 : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
      fun ⟨z, hz, h1, h2⟩ ↦ (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm ▸ hz⟩
  rw [hpre]
  exact MeasurableSet.iUnion (fun _ ↦ MeasurableSet.iUnion (fun _ ↦ measurableSet_Ico))

private theorem measurable_evalInt {f : Ω → RandMem} (hf : MeasurableMem f) (e : IntExpr) :
    Measurable (fun ω ↦ evalInt e (f ω)) := by
  rcases hf with ⟨himem, _, hiarr, _, _, _⟩
  induction e with
  | const _ => exact measurable_const
  | var k => exact himem k
  | arr a _ ih => exact measurable_apply_countable ih (hiarr a)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | div _ _ ih₁ ih₂ =>
    exact (measurable_of_countable (fun p : ℤ × ℤ ↦ p.1 / p.2)).comp (ih₁.prodMk ih₂)
  | mod _ _ ih₁ ih₂ =>
    exact (measurable_of_countable (fun p : ℤ × ℤ ↦ p.1 % p.2)).comp (ih₁.prodMk ih₂)

private theorem measurable_evalReal {f : Ω → RandMem} (hf : MeasurableMem f) (e : RealExpr) :
    Measurable (fun ω ↦ evalReal e (f ω)) := by
  have ⟨_, hrmem, _, hrarr, _, _⟩ := hf
  induction e with
  | qConst _ => exact measurable_const
  | ofInt e => exact (measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp (measurable_evalInt hf e)
  | var k => exact hrmem k
  | arr a idx => exact measurable_apply_countable (measurable_evalInt hf idx) (hrarr a)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | div _ _ ih₁ ih₂ => exact ih₁.div ih₂
  | sqrt _ ih => exact Real.continuous_sqrt.measurable.comp ih

private theorem measurable_evalBool {f : Ω → RandMem} (hf : MeasurableMem f) (b : BoolExpr) :
    Measurable (fun ω ↦ evalBool b (f ω)) := by
  induction b with
  | bTrue => exact measurable_const
  | iEq a b =>
    exact (measurable_of_countable (fun p : ℤ × ℤ ↦ decide (p.1 = p.2))).comp
      ((measurable_evalInt hf a).prodMk (measurable_evalInt hf b))
  | iLt a b =>
    exact (measurable_of_countable (fun p : ℤ × ℤ ↦ decide (p.1 < p.2))).comp
      ((measurable_evalInt hf a).prodMk (measurable_evalInt hf b))
  | rLt a b =>
    have hlt := measurableSet_lt (measurable_evalReal hf a) (measurable_evalReal hf b)
    have heq : (fun ω ↦ evalBool (.rLt a b) (f ω)) =
        fun ω ↦ if evalReal a (f ω) < evalReal b (f ω) then true else false := by
      ext ω; simp only [evalBool_rLt]
      by_cases h : evalReal a (f ω) < evalReal b (f ω) <;> simp [h]
    rw [heq]; exact Measurable.ite hlt measurable_const measurable_const
  | not _ ih => exact (measurable_of_countable (fun x : Bool ↦ !x)).comp ih
  | and _ _ ih₁ ih₂ =>
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp (ih₁.prodMk ih₂)

private theorem measurableMem_ite {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {ω | p ω}) {f g : Ω → RandMem}
    (hf : MeasurableMem f) (hg : MeasurableMem g) :
    MeasurableMem (fun ω ↦ if p ω then f ω else g ω) := by
  rcases hf with ⟨hfi, hfr, hfia, hfra, hfrx, hfs⟩
  rcases hg with ⟨hgi, hgr, hgia, hgra, hgrx, hgs⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun a j ↦ ?_, fun a j ↦ ?_, ?_, ?_⟩
  · simpa only [apply_ite (fun m : RandMem ↦ m.imem k)] using Measurable.ite hp (hfi k) (hgi k)
  · simpa only [apply_ite (fun m : RandMem ↦ m.rmem k)] using Measurable.ite hp (hfr k) (hgr k)
  · simpa only [apply_ite (fun m : RandMem ↦ m.iarr a j)] using
      Measurable.ite hp (hfia a j) (hgia a j)
  · simpa only [apply_ite (fun m : RandMem ↦ m.rarr a j)] using
      Measurable.ite hp (hfra a j) (hgra a j)
  · simpa only [apply_ite RandMem.randIdx] using Measurable.ite hp hfrx hgrx
  · simpa only [apply_ite RandMem.steps] using Measurable.ite hp hfs hgs

private theorem measurableMem_apply_countable {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {g : Ω → ι} (hg : Measurable g) {H : ι → Ω → RandMem}
    (hH : ∀ i, MeasurableMem (H i)) : MeasurableMem (fun ω ↦ H (g ω) ω) :=
  ⟨fun k ↦ measurable_apply_countable hg (fun i ↦ (hH i).1 k),
   fun k ↦ measurable_apply_countable hg (fun i ↦ (hH i).2.1 k),
   fun a j ↦ measurable_apply_countable hg (fun i ↦ (hH i).2.2.1 a j),
   fun a j ↦ measurable_apply_countable hg (fun i ↦ (hH i).2.2.2.1 a j),
   measurable_apply_countable hg (fun i ↦ (hH i).2.2.2.2.1),
   measurable_apply_countable hg (fun i ↦ (hH i).2.2.2.2.2)⟩

private theorem measurableMem_add_steps {f : Ω → RandMem} (hf : MeasurableMem f) :
    MeasurableMem (fun ω ↦ { f ω with steps := (f ω).steps + 1 }) :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.add measurable_const⟩

private theorem measurableMem_update_imem {f : Ω → RandMem} (hf : MeasurableMem f) (dst : ℕ)
    {v : Ω → ℤ} (hv : Measurable v) :
    MeasurableMem (fun ω ↦
      { f ω with imem := Function.update (f ω).imem dst (v ω), steps := (f ω).steps + 1 }) := by
  refine ⟨fun k ↦ ?_, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
    hf.2.2.2.2.2.add measurable_const⟩
  by_cases h : k = dst
  · subst h; simpa [Function.update] using hv
  · simpa [Function.update, h] using hf.1 k

private theorem measurableMem_update_rmem {f : Ω → RandMem} (hf : MeasurableMem f) (dst : ℕ)
    {v : Ω → ℝ} (hv : Measurable v) :
    MeasurableMem (fun ω ↦
      { f ω with rmem := Function.update (f ω).rmem dst (v ω), steps := (f ω).steps + 1 }) := by
  refine ⟨hf.1, fun k ↦ ?_, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
    hf.2.2.2.2.2.add measurable_const⟩
  by_cases h : k = dst
  · subst h; simpa [Function.update] using hv
  · simpa [Function.update, h] using hf.2.1 k

end Measurability

private theorem measurableMem_execForLoop {step : RandMem → (ℕ → ℝ) → RandMem}
    (hstep : ∀ f, MeasurableMem f → MeasurableMem (fun ω ↦ step (f ω) ω))
    (idx k cur : ℕ) {f : (ℕ → ℝ) → RandMem} (hf : MeasurableMem f) :
    MeasurableMem (fun ω ↦ execForLoop (fun m ↦ step m ω) idx k cur (f ω)) := by
  induction k generalizing cur f with
  | zero => exact hf
  | succ k ih =>
    simp only [execForLoop_succ]
    exact ih (cur + 1) (hstep _ (measurableMem_update_imem hf idx measurable_const))

private theorem measurableMem_execWhileBounded (cond : BoolExpr)
    {step : RandMem → (ℕ → ℝ) → RandMem}
    (hstep : ∀ f, MeasurableMem f → MeasurableMem (fun ω ↦ step (f ω) ω))
    (k : ℕ) {f : (ℕ → ℝ) → RandMem} (hf : MeasurableMem f) :
    MeasurableMem (fun ω ↦ execWhileBounded cond (fun m ↦ step m ω) k (f ω)) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    simp only [execWhileBounded_succ, evalBool_with_steps]
    have hf' := measurableMem_add_steps hf
    have hcond : MeasurableSet {ω | evalBool cond (f ω) = true} :=
      (measurable_evalBool hf cond) (measurableSet_singleton true)
    exact measurableMem_ite hcond (ih (hstep _ hf')) hf'

/-- Executing any statement on a measurable memory family yields a measurable memory family
with respect to the random stream `ω : ℕ → ℝ`. -/
theorem measurableMem_execStmt (s : RandStmt) {f : (ℕ → ℝ) → RandMem} (hf : MeasurableMem f) :
    MeasurableMem (fun ω ↦ execStmt s (f ω) ω) := by
  induction s generalizing f with
  | skip => exact hf
  | setI dst e =>
    simp only [execStmt_setI]; exact measurableMem_update_imem hf dst (measurable_evalInt hf e)
  | setIFloor dst e =>
    simp only [execStmt_setIFloor]
    exact measurableMem_update_imem hf dst (measurable_intFloor.comp (measurable_evalReal hf e))
  | setR dst e =>
    simp only [execStmt_setR]; exact measurableMem_update_rmem hf dst (measurable_evalReal hf e)
  | setArrI a idx val =>
    simp only [execStmt_setArrI]
    have hidx := measurable_evalInt hf idx
    have hval := measurable_evalInt hf val
    refine ⟨hf.1, hf.2.1, fun b j ↦ ?_, hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.add measurable_const⟩
    by_cases hb : b = a
    · subst hb; simp only [Function.update_self]
      have heq : (fun ω ↦ Function.update ((f ω).iarr b) (evalInt idx (f ω))
            (evalInt val (f ω)) j) =
          fun ω ↦ if j = evalInt idx (f ω) then evalInt val (f ω) else (f ω).iarr b j := by
        ext ω; simp [Function.update]
      rw [heq]
      exact Measurable.ite (measurableSet_eq_fun measurable_const hidx) hval (hf.2.2.1 b j)
    · simpa [Function.update, hb] using hf.2.2.1 b j
  | setArrR a idx val =>
    simp only [execStmt_setArrR]
    have hidx := measurable_evalInt hf idx
    have hval := measurable_evalReal hf val
    refine ⟨hf.1, hf.2.1, hf.2.2.1, fun b j ↦ ?_, hf.2.2.2.2.1,
      hf.2.2.2.2.2.add measurable_const⟩
    by_cases hb : b = a
    · subst hb; simp only [Function.update_self]
      have heq : (fun ω ↦ Function.update ((f ω).rarr b) (evalInt idx (f ω))
            (evalReal val (f ω)) j) =
          fun ω ↦ if j = evalInt idx (f ω) then evalReal val (f ω) else (f ω).rarr b j := by
        ext ω; simp [Function.update]
      rw [heq]
      exact Measurable.ite (measurableSet_eq_fun measurable_const hidx) hval (hf.2.2.2.1 b j)
    · simpa [Function.update, hb] using hf.2.2.2.1 b j
  | sampleUnif dst lo hi =>
    simp only [execStmt_sampleUnif]
    have hlo := measurable_evalReal hf lo
    have hhi := measurable_evalReal hf hi
    have hdraw : Measurable (fun ω : ℕ → ℝ ↦ ω (f ω).randIdx) :=
      measurable_apply_countable hf.2.2.2.2.1 (fun i ↦ measurable_pi_apply i)
    have hval : Measurable (fun ω : ℕ → ℝ ↦ evalReal lo (f ω) +
        (evalReal hi (f ω) - evalReal lo (f ω)) * ω (f ω).randIdx) :=
      hlo.add ((hhi.sub hlo).mul hdraw)
    refine ⟨hf.1, fun k ↦ ?_, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1.add measurable_const,
      hf.2.2.2.2.2.add measurable_const⟩
    by_cases h : k = dst
    · subst h; simpa [Function.update] using hval
    · simpa [Function.update, h] using hf.2.1 k
  | seq _ _ ih₁ ih₂ => simp only [execStmt_seq]; exact ih₂ (ih₁ hf)
  | ite cond _ _ ih₁ ih₂ =>
    simp only [execStmt_ite]
    have hcond : MeasurableSet {ω | evalBool cond (f ω) = true} :=
      (measurable_evalBool hf cond) (measurableSet_singleton true)
    exact measurableMem_ite hcond (ih₁ (measurableMem_add_steps hf))
      (ih₂ (measurableMem_add_steps hf))
  | forLoop idx bound _ ih =>
    simp only [execStmt_forLoop]
    have hbound : Measurable (fun ω ↦ (evalInt bound (f ω)).toNat) :=
      (measurable_of_countable Int.toNat).comp (measurable_evalInt hf bound)
    exact measurableMem_apply_countable hbound (fun k ↦
      measurableMem_execForLoop (fun _ hg ↦ ih hg) idx k 0 (measurableMem_add_steps hf))
  | whileBounded maxIter cond _ ih =>
    simp only [execStmt_whileBounded]
    have hmax : Measurable (fun ω ↦ (evalInt maxIter (f ω)).toNat) :=
      (measurable_of_countable Int.toNat).comp (measurable_evalInt hf maxIter)
    exact measurableMem_apply_countable hmax (fun k ↦
      measurableMem_execWhileBounded cond (fun _ hg ↦ ih hg) k (measurableMem_add_steps hf))

/-- Measurability of integer register `k` after executing `s` from fixed memory `m`. -/
theorem measurable_execStmt_imem (s : RandStmt) (m : RandMem) (k : ℕ) :
    Measurable (fun ω ↦ (execStmt s m ω).imem k) :=
  (measurableMem_execStmt s (measurableMem_const m)).1 k

/-- Measurability of real register `k` after executing `s` from fixed memory `m`. -/
theorem measurable_execStmt_rmem (s : RandStmt) (m : RandMem) (k : ℕ) :
    Measurable (fun ω ↦ (execStmt s m ω).rmem k) :=
  (measurableMem_execStmt s (measurableMem_const m)).2.1 k

/-- Measurability of integer array entry `(a, j)` after executing `s` from fixed memory `m`. -/
theorem measurable_execStmt_iarr (s : RandStmt) (m : RandMem) (a : ℕ) (j : ℤ) :
    Measurable (fun ω ↦ (execStmt s m ω).iarr a j) :=
  (measurableMem_execStmt s (measurableMem_const m)).2.2.1 a j

/-- Measurability of real array entry `(a, j)` after executing `s` from fixed memory `m`. -/
theorem measurable_execStmt_rarr (s : RandStmt) (m : RandMem) (a : ℕ) (j : ℤ) :
    Measurable (fun ω ↦ (execStmt s m ω).rarr a j) :=
  (measurableMem_execStmt s (measurableMem_const m)).2.2.2.1 a j

/-- Measurability of `randIdx` after executing `s` from fixed memory `m`. -/
theorem measurable_execStmt_randIdx (s : RandStmt) (m : RandMem) :
    Measurable (fun ω ↦ (execStmt s m ω).randIdx) :=
  (measurableMem_execStmt s (measurableMem_const m)).2.2.2.2.1

/-- Measurability of `steps` after executing `s` from fixed memory `m`. -/
theorem measurable_execStmt_steps (s : RandStmt) (m : RandMem) :
    Measurable (fun ω ↦ (execStmt s m ω).steps) :=
  (measurableMem_execStmt s (measurableMem_const m)).2.2.2.2.2

/-! ### Section 4: Approximation and Sampling Definitions -/

/-- `x'` is an `ε`-multiplicative approximation to `x` if `exp(-ε) * x ≤ x' ≤ exp(ε) * x`. -/
def IsMulApprox (ε x x' : ℝ) : Prop :=
  Real.exp (-ε) * x ≤ x' ∧ x' ≤ Real.exp ε * x

/-- Definitional expansion of `IsMulApprox`. -/
theorem isMulApprox_def (ε x x' : ℝ) :
    IsMulApprox ε x x' = (Real.exp (-ε) * x ≤ x' ∧ x' ≤ Real.exp ε * x) := by rfl

/-- Characterization of `IsMulApprox` by its two exponential bounds. -/
theorem isMulApprox_iff (ε x x' : ℝ) :
    IsMulApprox ε x x' ↔ Real.exp (-ε) * x ≤ x' ∧ x' ≤ Real.exp ε * x := by rfl

/-- Reflexivity of multiplicative approximation for `ε ≥ 0` and `x ≥ 0`. -/
theorem IsMulApprox.refl {ε x : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) : IsMulApprox ε x x := by
  refine ⟨?_, ?_⟩
  · calc Real.exp (-ε) * x ≤ 1 * x := by gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      _ = x := one_mul x
  · calc x = 1 * x := (one_mul x).symm
      _ ≤ Real.exp ε * x := by gcongr; exact Real.one_le_exp hε

/-- Symmetry of multiplicative approximation. -/
theorem IsMulApprox.symm {ε x x' : ℝ} (h : IsMulApprox ε x x') : IsMulApprox ε x' x := by
  rcases h with ⟨h₁, h₂⟩
  refine ⟨?_, ?_⟩
  · calc Real.exp (-ε) * x' ≤ Real.exp (-ε) * (Real.exp ε * x) :=
          mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)
      _ = x := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · calc x = Real.exp ε * (Real.exp (-ε) * x) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp ε * x' := mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)

/-- Transitivity of multiplicative approximation with additive error parameters. -/
theorem IsMulApprox.trans {ε₁ ε₂ x y z : ℝ} (hxy : IsMulApprox ε₁ x y)
    (hyz : IsMulApprox ε₂ y z) : IsMulApprox (ε₁ + ε₂) x z := by
  rcases hxy with ⟨h₁, h₂⟩; rcases hyz with ⟨h₃, h₄⟩
  refine ⟨?_, ?_⟩
  · calc Real.exp (-(ε₁ + ε₂)) * x = Real.exp (-ε₂) * (Real.exp (-ε₁) * x) := by
          rw [neg_add, add_comm (-ε₁), Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-ε₂) * y := mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)
      _ ≤ z := h₃
  · calc z ≤ Real.exp ε₂ * y := h₄
      _ ≤ Real.exp ε₂ * (Real.exp ε₁ * x) := mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)
      _ = Real.exp (ε₁ + ε₂) * x := by rw [add_comm ε₁, Real.exp_add, mul_assoc]

/-- Monotonicity of multiplicative approximation in `ε` for `x ≥ 0`. -/
theorem IsMulApprox.mono {ε₁ ε₂ x x' : ℝ} (hε : ε₁ ≤ ε₂) (hx : 0 ≤ x)
    (h : IsMulApprox ε₁ x x') : IsMulApprox ε₂ x x' :=
  ⟨le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hε)) hx) h.1,
   le_trans h.2 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) hx)⟩

/-- An absolute error bound `|x' - x| ≤ (1 - exp(-ε)) * x` implies `IsMulApprox ε x x'`. -/
theorem IsMulApprox.of_abs_sub_le {ε x x' : ℝ} (hx : 0 ≤ x)
    (h : |x' - x| ≤ (1 - Real.exp (-ε)) * x) : IsMulApprox ε x x' := by
  rw [abs_sub_le_iff] at h
  have h1 := Real.add_one_le_exp ε
  have h2 := Real.add_one_le_exp (-ε)
  have hmul : (2 - Real.exp (-ε)) * x ≤ Real.exp ε * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  exact ⟨by linarith, by linarith⟩

/-- A random estimator `X` is a randomized `ε`-multiplicative approximation to `x` under `μ`
if `IsMulApprox ε x (X ω)` holds with probability at least `3 / 4`. -/
def IsRandMulApprox {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε x : ℝ)
    (X : Ω → ℝ) : Prop :=
  (3 / 4 : ℝ) ≤ μ.real {ω | IsMulApprox ε x (X ω)}

/-- Definitional expansion of `IsRandMulApprox`. -/
theorem isRandMulApprox_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε x : ℝ)
    (X : Ω → ℝ) :
    IsRandMulApprox μ ε x X = ((3 / 4 : ℝ) ≤ μ.real {ω | IsMulApprox ε x (X ω)}) := by rfl

/-- Characterization of `IsRandMulApprox`. -/
theorem isRandMulApprox_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε x : ℝ)
    (X : Ω → ℝ) :
    IsRandMulApprox μ ε x X ↔ (3 / 4 : ℝ) ≤ μ.real {ω | IsMulApprox ε x (X ω)} := by rfl

/-- An everywhere-accurate estimator is a randomized multiplicative approximation. -/
theorem IsRandMulApprox.of_deterministic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ε x : ℝ} {X : Ω → ℝ} (h : ∀ ω, IsMulApprox ε x (X ω)) :
    IsRandMulApprox μ ε x X := by
  have huniv : {ω | IsMulApprox ε x (X ω)} = Set.univ := Set.eq_univ_of_forall h
  rw [isRandMulApprox_iff, huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]; norm_num

/-- Monotonicity of `IsRandMulApprox` in the error tolerance `ε`. -/
theorem IsRandMulApprox.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ε₁ ε₂ x : ℝ} {X : Ω → ℝ} (hε : ε₁ ≤ ε₂) (hx : 0 ≤ x)
    (h : IsRandMulApprox μ ε₁ x X) : IsRandMulApprox μ ε₂ x X :=
  le_trans h (measureReal_mono (fun _ hω ↦ hω.mono hε hx))

/-- Two measures are `ε`-close in distribution if `0 ≤ ε` and their extended total variation
distance `etvDist μ ν` is at most `2 * ENNReal.ofReal ε`. Using `etvDist` ensures infinite measures
are never vacuously `ε`-close. -/
def IsDistApprox {α : Type*} [MeasurableSpace α] (ε : ℝ) (μ ν : Measure α) : Prop :=
  0 ≤ ε ∧ MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal ε

/-- Definitional expansion of `IsDistApprox`. -/
theorem isDistApprox_def {α : Type*} [MeasurableSpace α] (ε : ℝ) (μ ν : Measure α) :
    IsDistApprox ε μ ν = (0 ≤ ε ∧ MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal ε) := by rfl

/-- Characterization of `IsDistApprox`. -/
theorem isDistApprox_iff {α : Type*} [MeasurableSpace α] (ε : ℝ) (μ ν : Measure α) :
    IsDistApprox ε μ ν ↔ 0 ≤ ε ∧ MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal ε := by rfl

/-- Equivalence between `IsDistApprox` and the real-valued half-`tvDist` bound for finite
measures. -/
theorem isDistApprox_iff_tvDist {α : Type*} [MeasurableSpace α] (ε : ℝ) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsDistApprox ε μ ν ↔ 0 ≤ ε ∧ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν ≤ ε := by
  rw [isDistApprox_iff]
  refine and_congr_right fun hε ↦ ?_
  rw [← MeasureTheory.ofReal_tvDist μ ν]
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ε = ENNReal.ofReal (2 * ε) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  rw [h2, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hε)]
  constructor <;> intro h <;> linarith

/-- Reflexivity of distributional approximation for finite measures when `ε ≥ 0`. -/
theorem IsDistApprox.refl {α : Type*} [MeasurableSpace α] {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure α) [IsFiniteMeasure μ] : IsDistApprox ε μ μ :=
  ⟨hε, by simp [MeasureTheory.etvDist_self]⟩

/-- Symmetry of distributional approximation. -/
theorem IsDistApprox.symm {α : Type*} [MeasurableSpace α] {ε : ℝ} {μ ν : Measure α}
    (h : IsDistApprox ε μ ν) : IsDistApprox ε ν μ :=
  ⟨h.left, by simpa [MeasureTheory.etvDist_comm] using h.right⟩

/-- Triangle inequality for distributional approximation. -/
theorem IsDistApprox.trans {α : Type*} [MeasurableSpace α] {ε₁ ε₂ : ℝ} {μ ν ρ : Measure α}
    (h₁ : IsDistApprox ε₁ μ ν) (h₂ : IsDistApprox ε₂ ν ρ) :
    IsDistApprox (ε₁ + ε₂) μ ρ := by
  refine ⟨add_nonneg h₁.left h₂.left, ?_⟩
  calc MeasureTheory.etvDist μ ρ
      ≤ MeasureTheory.etvDist μ ν + MeasureTheory.etvDist ν ρ :=
        MeasureTheory.etvDist_triangle μ ν ρ
    _ ≤ 2 * ENNReal.ofReal ε₁ + 2 * ENNReal.ofReal ε₂ := add_le_add h₁.right h₂.right
    _ = 2 * ENNReal.ofReal (ε₁ + ε₂) := by
        rw [← mul_add, ← ENNReal.ofReal_add h₁.left h₂.left]

/-- Monotonicity of distributional approximation in `ε`. -/
theorem IsDistApprox.mono {α : Type*} [MeasurableSpace α] {ε₁ ε₂ : ℝ} {μ ν : Measure α}
    (hε : ε₁ ≤ ε₂) (h : IsDistApprox ε₁ μ ν) : IsDistApprox ε₂ μ ν :=
  ⟨h.left.trans hε, h.right.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hε) 2)⟩

private theorem etvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  classical
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · rcases hfin with ⟨hμ, hν⟩
    have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
    have : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
    rw [etvDist_eq_iSup_finPartition_eNorm, etvDist_eq_iSup_finPartition_eNorm]
    refine iSup_le fun P ↦ ?_
    let g : {s : Set β // MeasurableSet s} → {s : Set α // MeasurableSet s} :=
      fun s ↦ ⟨f ⁻¹' s.1, hf s.2⟩
    have hg_disj : ∀ {p q : {s : Set β // MeasurableSet s}},
        Disjoint p q → Disjoint (g p) (g q) := by
      intro p q h
      rw [disjoint_iff] at h ⊢
      exact Subtype.ext (by
        have h' : p.1 ∩ q.1 = ∅ := congrArg Subtype.val h
        change f ⁻¹' p.1 ∩ f ⁻¹' q.1 = ∅
        rw [← Set.preimage_inter, h', Set.preimage_empty])
    let S := P.parts.filter fun p ↦ g p ≠ ⊥
    have hdisj : (S.image g : Set {s : Set α // MeasurableSet s}).PairwiseDisjoint id := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hxy (congrArg g h)
      exact hg_disj (P.supIndep.pairwiseDisjoint
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq)
    have hsup_val : ∀ {T : Finset {s : Set β // MeasurableSet s}} {y : β},
        y ∈ (T.sup id : {s : Set β // MeasurableSet s}).1 ↔ ∃ p ∈ T, y ∈ p.1 := by
      intro T y
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sup_insert, id_eq, Finset.mem_insert, exists_eq_or_imp]
        change y ∈ a.1 ∪ (s.sup id).1 ↔ _
        rw [Set.mem_union, ih]
    have hsup : (S.image g).sup id = ⟨Set.univ, MeasurableSet.univ⟩ := by
      apply Subtype.ext
      ext x
      simp only [Set.mem_univ, iff_true]
      have hfx : f x ∈ (P.parts.sup id : {s : Set β // MeasurableSet s}).1 := by
        rw [P.sup_parts]; trivial
      rcases hsup_val.mp hfx with ⟨p, hp, hfxp⟩
      have hgp : g p ≠ ⊥ := by
        intro hbot
        have : x ∈ (⊥ : {s : Set α // MeasurableSet s}).1 := hbot ▸ hfxp
        exact this
      have hmemS : g p ∈ S.image g :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hgp⟩, rfl⟩
      have hle : g p ≤ (S.image g).sup id := Finset.le_sup (f := id) hmemS
      exact hle hfxp
    let Q : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : {s : Set α // MeasurableSet s}) :=
      { parts := S.image g
        supIndep := hdisj.supIndep
        sup_parts := hsup
        bot_notMem := by
          intro hbot
          rcases Finset.mem_image.mp hbot with ⟨p, hp, hgp⟩
          exact (Finset.mem_filter.mp hp).2 hgp }
    have hreal_map : ∀ (m : Measure α) (p : {s : Set β // MeasurableSet s}),
        (m.map f).real p.1 = m.real (g p).1 := fun m p ↦ by
      simp [Measure.real_def, Measure.map_apply hf p.2, g]
    have hsum_eq : ∑ p ∈ P.parts, ‖(μ.map f).real p.1 - (ν.map f).real p.1‖ₑ =
        ∑ q ∈ Q.parts, ‖μ.real q.1 - ν.real q.1‖ₑ := by
      have h1 : ∑ p ∈ P.parts, ‖(μ.map f).real p.1 - (ν.map f).real p.1‖ₑ =
          ∑ p ∈ S, ‖μ.real (g p).1 - ν.real (g p).1‖ₑ := by
        rw [← Finset.sum_filter_add_sum_filter_not P.parts (fun p ↦ g p ≠ ⊥)]
        have hzero : ∑ p ∈ P.parts.filter (fun p ↦ ¬ g p ≠ ⊥),
            ‖(μ.map f).real p.1 - (ν.map f).real p.1‖ₑ = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hbot : g p = ⊥ := not_not.mp (Finset.mem_filter.mp hp).2
          have hpre : (g p).1 = ∅ := congrArg Subtype.val hbot
          rw [hreal_map μ p, hreal_map ν p, hpre]
          simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hreal_map μ p, hreal_map ν p]
      rw [h1, Finset.sum_image]
      intro p hp q hq hpq
      by_contra hne
      have hdisj_g : Disjoint (g p) (g q) := hg_disj (P.supIndep.pairwiseDisjoint
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne)
      rw [hpq, disjoint_self] at hdisj_g
      exact (Finset.mem_filter.mp hq).2 hdisj_g
    rw [hsum_eq]
    exact le_iSup (fun Q : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ :
      {s : Set α // MeasurableSet s}) ↦ ∑ q ∈ Q.parts, ‖μ.real q.1 - ν.real q.1‖ₑ) Q
  · rw [etvDist_of_not_isFiniteMeasure hfin]; exact le_top

/-- Data-processing inequality for `IsDistApprox`: pushing both measures forward along any
measurable map `f` cannot increase their total variation distance. -/
theorem IsDistApprox.of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ε : ℝ}
    {μ ν : Measure α} {f : α → β} (hf : Measurable f) (h : IsDistApprox ε μ ν) :
    IsDistApprox ε (μ.map f) (ν.map f) :=
  ⟨h.left, (etvDist_map_le hf μ ν).trans h.right⟩

/-! ### Section 5: Uniform-Interval Sampling Witness -/

/-- One-step randomized program sampling uniformly from `[rmem 1, rmem 2)` into `rmem 0`. -/
def sampleUnifIntervalProg : RandStmt := .sampleUnif 0 (.var 1) (.var 2)

/-- Definitional expansion of `sampleUnifIntervalProg`. -/
theorem sampleUnifIntervalProg_def :
    sampleUnifIntervalProg = .sampleUnif 0 (.var 1) (.var 2) := by rfl

@[simp] theorem execStmt_sampleUnifIntervalProg_rmem_zero (m : RandMem) (ω : ℕ → ℝ) :
    (execStmt sampleUnifIntervalProg m ω).rmem 0 =
      m.rmem 1 + (m.rmem 2 - m.rmem 1) * ω m.randIdx := by
  simp [sampleUnifIntervalProg_def]

@[simp] theorem execStmt_sampleUnifIntervalProg_steps (m : RandMem) (ω : ℕ → ℝ) :
    (execStmt sampleUnifIntervalProg m ω).steps = m.steps + 1 := by
  simp [sampleUnifIntervalProg_def]

@[simp] theorem execStmt_sampleUnifIntervalProg_randIdx (m : RandMem) (ω : ℕ → ℝ) :
    (execStmt sampleUnifIntervalProg m ω).randIdx = m.randIdx + 1 := by
  simp [sampleUnifIntervalProg_def]

/-- For `a < b`, the pushforward distribution of `sampleUnifIntervalProg` under
`unifStreamMeasure` is the uniform probability measure on `[a, b)`. -/
theorem map_execStmt_sampleUnifIntervalProg (m : RandMem) {a b : ℝ}
    (ha : m.rmem 1 = a) (hb : m.rmem 2 = b) (hab : a < b) :
    unifStreamMeasure.map (fun ω ↦ (execStmt sampleUnifIntervalProg m ω).rmem 0) =
      ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Ico a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfun : (fun ω : ℕ → ℝ ↦ (execStmt sampleUnifIntervalProg m ω).rmem 0) =
      (fun x : ℝ ↦ a + (b - a) * x) ∘ (fun ω : ℕ → ℝ ↦ ω m.randIdx) := by
    ext ω; simp [execStmt_sampleUnifIntervalProg_rmem_zero, ha, hb]
  have haff_meas : Measurable (fun x : ℝ ↦ a + (b - a) * x) :=
    (measurable_const_add a).comp (measurable_const_mul (b - a))
  rw [hfun, ← Measure.map_map haff_meas (measurable_pi_apply m.randIdx), unifStreamMeasure_def,
    Measure.infinitePi_map_eval, unifUnitMeasure_def]
  ext S hS
  rw [Measure.map_apply haff_meas hS, Measure.restrict_apply (haff_meas hS)]
  have hpre : (fun x : ℝ ↦ a + (b - a) * x) ⁻¹' Set.Ico a b = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨_h1, _h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hinter : ((fun x : ℝ ↦ a + (b - a) * x) ⁻¹' S) ∩ Set.Ico (0 : ℝ) 1 =
      (fun x : ℝ ↦ a + (b - a) * x) ⁻¹' (S ∩ Set.Ico a b) := by
    rw [Set.preimage_inter, hpre]
  rw [hinter, ← Measure.map_apply haff_meas (hS.inter measurableSet_Ico)]
  have hcomp : (fun x : ℝ ↦ a + (b - a) * x) = (a + ·) ∘ ((b - a) * ·) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add a) (measurable_const_mul (b - a)),
    Real.map_volume_mul_left hba.ne', Measure.map_smul, map_add_left_eq_self,
    abs_of_pos (inv_pos.mpr hba)]
  · simp only [smul_apply, Measure.restrict_apply hS]
  · exact (measurable_const_add a).aemeasurable

/-- Zero total variation distance between the output law of `sampleUnifIntervalProg` and the
uniform probability measure on `[a, b)` for `a < b`. -/
theorem isDistApprox_sampleUnifIntervalProg (m : RandMem) {a b : ℝ}
    (ha : m.rmem 1 = a) (hb : m.rmem 2 = b) (hab : a < b) :
    IsDistApprox 0 (unifStreamMeasure.map (fun ω ↦ (execStmt sampleUnifIntervalProg m ω).rmem 0))
      (ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Ico a b)) := by
  have hfin : IsFiniteMeasure
      (unifStreamMeasure.map (fun ω ↦ (execStmt sampleUnifIntervalProg m ω).rmem 0)) :=
    Measure.isFiniteMeasure_map _ _
  rw [map_execStmt_sampleUnifIntervalProg m ha hb hab] at hfin ⊢
  exact IsDistApprox.refl le_rfl _

end PaperLib.Computability.Complexity.RealRAM

end
