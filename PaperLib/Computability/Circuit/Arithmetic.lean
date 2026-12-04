module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuits, Multiplicative Depth, and Rational Growth Bounds

This module formalizes straight-line arithmetic circuits over `{+, -, ×, ×ζ, max, min, >}`
together with real and rational evaluation, rational-cast agreement, combinational and
multiplicative depth, well-behavedness, and explicit rational magnitude and
numerator/denominator growth bounds under multiplicative depth.

## Main definitions

- `PaperLib.ArithCircuit.Wire`: stage-$k$ arithmetic wires over $\mathbb{Q}$, input variables
  $\alpha$, and prior gate outputs `Fin k`.
- `PaperLib.ArithCircuit.Gate`: stage-$k$ arithmetic gates over
  `{+, -, ×, ×ζ, max, min, >}`.
- `PaperLib.ArithCircuit.Circuit`: topologically ordered straight-line arithmetic circuits,
  with real/rational evaluation (`evalReal`, `evalRat`), combinational depth (`depth`),
  multiplicative depth (`mulDepth`), and constant bounds (`HasConstBound`).
- `PaperLib.ArithCircuit.IsWellBehaved`: the $B$-well-behavedness predicate
  $2^{\mathrm{mulDepth}(C)} \le B (\mathrm{size}(C) + 2)$.

## Main results

- `PaperLib.ArithCircuit.Circuit.evalReal_ratCast`: real evaluation on rational-cast inputs
  equals the real cast of exact rational evaluation.
- `PaperLib.ArithCircuit.evalRat_abs_le`: rational magnitude bound in terms of combinational
  and multiplicative depth.
- `PaperLib.ArithCircuit.rat_num_den_bound`: explicit numerator and denominator bounds under
  multiplicative depth.
- `PaperLib.ArithCircuit.rat_num_den_bound_of_isWellBehaved`: polynomial bit-length bounds
  for $B$-well-behaved circuits.
- `PaperLib.ArithCircuit.forall_exists_not_isWellBehaved`: repeated squaring violates
  $B$-well-behavedness for every $B \in \mathbb{N}$.

## References

- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997.
- J. Fearnley, P. W. Goldberg, A. Hollender, and R. Savani, *The Complexity of Gradient Descent:
  CLS = PPAD ∩ PLS*, Journal of the ACM 70(1), 2023, doi:10.1145/3568163.
-/

public section

namespace PaperLib.ArithCircuit

/-! ### Arithmetic Stage Wires -/

/-- A wire available at stage $k \in \mathbb{N}$ of an arithmetic circuit over $\alpha$. -/
inductive Wire (α : Type*) (k : ℕ) : Type _ where
  /-- Rational constant wire carrying $q \in \mathbb{Q}$. -/
  | const (q : ℚ) : Wire α k
  /-- Primary input wire labeled by variable $x \in \alpha$. -/
  | input (x : α) : Wire α k
  /-- Internal wire referencing an earlier gate $j \in \mathrm{Fin}\, k$. -/
  | gate (j : Fin k) : Wire α k
  deriving DecidableEq

namespace Wire

/-- Equivalence between stage-$k$ arithmetic wires and
$\mathbb{Q} \oplus \alpha \oplus \mathrm{Fin}\, k$. -/
@[expose, simps]
def equivSum (α : Type*) (k : ℕ) : Wire α k ≃ ℚ ⊕ α ⊕ Fin k where
  toFun
    | .const q => Sum.inl q
    | .input x => Sum.inr (Sum.inl x)
    | .gate j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl q => .const q
    | Sum.inr (Sum.inl x) => .input x
    | Sum.inr (Sum.inr j) => .gate j
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with q | (x | j) <;> rfl

instance instNontrivial {α : Type*} {k : ℕ} : Nontrivial (Wire α k) :=
  ⟨⟨.const 0, .const 1, fun h ↦ zero_ne_one (Wire.const.inj h)⟩⟩

section EvalAndDepth

variable {α R : Type*} {k : ℕ}

/-- Evaluates a stage-$k$ arithmetic wire in a carrier $R$ with `[RatCast R]`. -/
@[expose]
def evalVal [RatCast R] (v : α → R) (prev : Fin k → R) : Wire α k → R
  | .const q => (q : R)
  | .input x => v x
  | .gate j => prev j

@[simp, grind =] lemma evalVal_const [RatCast R] (v : α → R) (p : Fin k → R) (q : ℚ) :
    (Wire.const q : Wire α k).evalVal v p = (q : R) := rfl

@[simp, grind =] lemma evalVal_input [RatCast R] (v : α → R) (p : Fin k → R) (x : α) :
    (Wire.input x : Wire α k).evalVal v p = v x := rfl

@[simp, grind =] lemma evalVal_gate [RatCast R] (v : α → R) (p : Fin k → R) (j : Fin k) :
    (Wire.gate j : Wire α k).evalVal v p = p j := rfl

/-- On rational inputs and prior values, real wire evaluation agrees with the cast of rational
wire evaluation. -/
lemma evalVal_ratCast (v : α → ℚ) (prev : Fin k → ℚ) (w : Wire α k) :
    w.evalVal (fun x ↦ (v x : ℝ)) (fun j ↦ (prev j : ℝ)) =
      ((w.evalVal (R := ℚ) v prev : ℚ) : ℝ) := by
  cases w with
  | const q => simp [Rat.cast_id]
  | input _ => rfl
  | gate _ => rfl

/-- Depth value of a stage-$k$ arithmetic wire given prior gate depths `prev`. -/
@[expose]
def depthVal (prev : Fin k → ℕ) : Wire α k → ℕ
  | .const _ => 0
  | .input _ => 0
  | .gate j => prev j

@[simp, grind =] lemma depthVal_const (p : Fin k → ℕ) (q : ℚ) :
    (Wire.const q : Wire α k).depthVal p = 0 := rfl

@[simp, grind =] lemma depthVal_input (p : Fin k → ℕ) (x : α) :
    (Wire.input x : Wire α k).depthVal p = 0 := rfl

@[simp, grind =] lemma depthVal_gate (p : Fin k → ℕ) (j : Fin k) :
    (Wire.gate j : Wire α k).depthVal p = p j := rfl

/-- Predicate stating that any rational constant on wire `w` has numerator and denominator bounded
by $M \in \mathbb{N}$. -/
def HasRatBound (M : ℕ) : Wire α k → Prop
  | .const q => q.num.natAbs ≤ M ∧ q.den ≤ M
  | _ => True

lemma hasRatBound_const_iff (M : ℕ) (q : ℚ) :
    (Wire.const q : Wire α k).HasRatBound M ↔ q.num.natAbs ≤ M ∧ q.den ≤ M := Iff.rfl

@[simp, grind .] lemma hasRatBound_input (M : ℕ) (x : α) :
    (Wire.input x : Wire α k).HasRatBound M := trivial

@[simp, grind .] lemma hasRatBound_gate (M : ℕ) (j : Fin k) :
    (Wire.gate j : Wire α k).HasRatBound M := trivial

end EvalAndDepth

end Wire

/-! ### Arithmetic Gates -/

/-- A stage-$k$ arithmetic gate over `{+, -, ×, ×ζ, max, min, >}` acting on `Wire α k`. -/
inductive Gate (α : Type*) (k : ℕ) : Type _ where
  /-- Binary addition $w_1 + w_2$. -/
  | add (w₁ w₂ : Wire α k) : Gate α k
  /-- Binary subtraction $w_1 - w_2$. -/
  | sub (w₁ w₂ : Wire α k) : Gate α k
  /-- Binary multiplication $w_1 \times w_2$. -/
  | mul (w₁ w₂ : Wire α k) : Gate α k
  /-- Constant scaling $c \cdot w$. -/
  | constMul (c : ℚ) (w : Wire α k) : Gate α k
  /-- Binary maximum $\max(w_1, w_2)$. -/
  | max (w₁ w₂ : Wire α k) : Gate α k
  /-- Binary minimum $\min(w_1, w_2)$. -/
  | min (w₁ w₂ : Wire α k) : Gate α k
  /-- Comparison gate returning $1$ if $w_1 > w_2$ else $0$. -/
  | gt (w₁ w₂ : Wire α k) : Gate α k
  deriving DecidableEq

namespace Gate

instance instNontrivial {α : Type*} {k : ℕ} : Nontrivial (Gate α k) :=
  ⟨⟨.add (.const 0) (.const 0), .sub (.const 0) (.const 0), fun h ↦ by cases h⟩⟩

section EvaluationAndDepth

variable {α : Type*} {k : ℕ}

/-- Evaluates a stage-$k$ arithmetic gate over $\mathbb{R}$; `gt` yields $1$ if $w_1 > w_2$ else
$0$. -/
@[expose]
noncomputable def evalValReal (v : α → ℝ) (prev : Fin k → ℝ) : Gate α k → ℝ
  | .add w₁ w₂ => w₁.evalVal v prev + w₂.evalVal v prev
  | .sub w₁ w₂ => w₁.evalVal v prev - w₂.evalVal v prev
  | .mul w₁ w₂ => w₁.evalVal v prev * w₂.evalVal v prev
  | .constMul c w => (c : ℝ) * w.evalVal v prev
  | .max w₁ w₂ => Max.max (w₁.evalVal v prev) (w₂.evalVal v prev)
  | .min w₁ w₂ => Min.min (w₁.evalVal v prev) (w₂.evalVal v prev)
  | .gt w₁ w₂ => if w₁.evalVal v prev > w₂.evalVal v prev then 1 else 0

@[simp, grind =] lemma evalValReal_add (v : α → ℝ) (p : Fin k → ℝ) (w₁ w₂ : Wire α k) :
    (Gate.add w₁ w₂).evalValReal v p = w₁.evalVal v p + w₂.evalVal v p := rfl

@[simp, grind =] lemma evalValReal_sub (v : α → ℝ) (p : Fin k → ℝ) (w₁ w₂ : Wire α k) :
    (Gate.sub w₁ w₂).evalValReal v p = w₁.evalVal v p - w₂.evalVal v p := rfl

@[simp, grind =] lemma evalValReal_mul (v : α → ℝ) (p : Fin k → ℝ) (w₁ w₂ : Wire α k) :
    (Gate.mul w₁ w₂).evalValReal v p = w₁.evalVal v p * w₂.evalVal v p := rfl

@[simp, grind =] lemma evalValReal_constMul (v : α → ℝ) (p : Fin k → ℝ) (c : ℚ) (w : Wire α k) :
    (Gate.constMul c w).evalValReal v p = (c : ℝ) * w.evalVal v p := rfl

@[simp, grind =] lemma evalValReal_max (v : α → ℝ) (p : Fin k → ℝ) (w₁ w₂ : Wire α k) :
    (Gate.max w₁ w₂).evalValReal v p = Max.max (w₁.evalVal v p) (w₂.evalVal v p) := rfl

@[simp, grind =] lemma evalValReal_min (v : α → ℝ) (p : Fin k → ℝ) (w₁ w₂ : Wire α k) :
    (Gate.min w₁ w₂).evalValReal v p = Min.min (w₁.evalVal v p) (w₂.evalVal v p) := rfl

@[simp, grind =] lemma evalValReal_gt (v : α → ℝ) (p : Fin k → ℝ) (w₁ w₂ : Wire α k) :
    (Gate.gt w₁ w₂).evalValReal v p = if w₁.evalVal v p > w₂.evalVal v p then 1 else 0 := rfl

/-- Evaluates a stage-$k$ arithmetic gate over $\mathbb{Q}$; `gt` yields $1$ if $w_1 > w_2$ else
$0$. -/
@[expose]
def evalValRat (v : α → ℚ) (prev : Fin k → ℚ) : Gate α k → ℚ
  | .add w₁ w₂ => w₁.evalVal v prev + w₂.evalVal v prev
  | .sub w₁ w₂ => w₁.evalVal v prev - w₂.evalVal v prev
  | .mul w₁ w₂ => w₁.evalVal v prev * w₂.evalVal v prev
  | .constMul c w => c * w.evalVal v prev
  | .max w₁ w₂ => Max.max (w₁.evalVal v prev) (w₂.evalVal v prev)
  | .min w₁ w₂ => Min.min (w₁.evalVal v prev) (w₂.evalVal v prev)
  | .gt w₁ w₂ => if w₁.evalVal v prev > w₂.evalVal v prev then 1 else 0

@[simp, grind =] lemma evalValRat_add (v : α → ℚ) (p : Fin k → ℚ) (w₁ w₂ : Wire α k) :
    (Gate.add w₁ w₂).evalValRat v p = w₁.evalVal v p + w₂.evalVal v p := rfl

@[simp, grind =] lemma evalValRat_sub (v : α → ℚ) (p : Fin k → ℚ) (w₁ w₂ : Wire α k) :
    (Gate.sub w₁ w₂).evalValRat v p = w₁.evalVal v p - w₂.evalVal v p := rfl

@[simp, grind =] lemma evalValRat_mul (v : α → ℚ) (p : Fin k → ℚ) (w₁ w₂ : Wire α k) :
    (Gate.mul w₁ w₂).evalValRat v p = w₁.evalVal v p * w₂.evalVal v p := rfl

@[simp, grind =] lemma evalValRat_constMul (v : α → ℚ) (p : Fin k → ℚ) (c : ℚ) (w : Wire α k) :
    (Gate.constMul c w).evalValRat v p = c * w.evalVal v p := rfl

@[simp, grind =] lemma evalValRat_max (v : α → ℚ) (p : Fin k → ℚ) (w₁ w₂ : Wire α k) :
    (Gate.max w₁ w₂).evalValRat v p = Max.max (w₁.evalVal v p) (w₂.evalVal v p) := rfl

@[simp, grind =] lemma evalValRat_min (v : α → ℚ) (p : Fin k → ℚ) (w₁ w₂ : Wire α k) :
    (Gate.min w₁ w₂).evalValRat v p = Min.min (w₁.evalVal v p) (w₂.evalVal v p) := rfl

@[simp, grind =] lemma evalValRat_gt (v : α → ℚ) (p : Fin k → ℚ) (w₁ w₂ : Wire α k) :
    (Gate.gt w₁ w₂).evalValRat v p = if w₁.evalVal v p > w₂.evalVal v p then 1 else 0 := rfl

/-- Real gate evaluation on rational-cast inputs agrees with the real cast of rational gate
evaluation. -/
lemma evalValReal_ratCast (v : α → ℚ) (prev : Fin k → ℚ) (g : Gate α k) :
    g.evalValReal (fun x ↦ (v x : ℝ)) (fun j ↦ (prev j : ℝ)) =
      ((g.evalValRat v prev : ℚ) : ℝ) := by
  cases g with
  | add _ _ => simp [Wire.evalVal_ratCast, Rat.cast_add]
  | sub _ _ => simp [Wire.evalVal_ratCast, Rat.cast_sub]
  | mul _ _ => simp [Wire.evalVal_ratCast, Rat.cast_mul]
  | constMul _ _ => simp [Wire.evalVal_ratCast, Rat.cast_mul]
  | max _ _ => simp [Wire.evalVal_ratCast, Rat.cast_max]
  | min _ _ => simp [Wire.evalVal_ratCast, Rat.cast_min]
  | gt _ _ =>
    simp only [evalValReal_gt, evalValRat_gt, Wire.evalVal_ratCast, gt_iff_lt, Rat.cast_lt]
    split_ifs <;> simp

/-- Combinational depth of a stage-$k$ arithmetic gate given prior gate depths `prev`. -/
@[expose]
def depthVal (prev : Fin k → ℕ) : Gate α k → ℕ
  | .add w₁ w₂ | .sub w₁ w₂ | .mul w₁ w₂ | .max w₁ w₂ | .min w₁ w₂ | .gt w₁ w₂ =>
    Max.max (w₁.depthVal prev) (w₂.depthVal prev) + 1
  | .constMul _ w => w.depthVal prev + 1

@[simp, grind =] lemma depthVal_add (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.add w₁ w₂).depthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

@[simp, grind =] lemma depthVal_sub (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.sub w₁ w₂).depthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

@[simp, grind =] lemma depthVal_mul (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.mul w₁ w₂).depthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

@[simp, grind =] lemma depthVal_constMul (p : Fin k → ℕ) (c : ℚ) (w : Wire α k) :
    (Gate.constMul c w).depthVal p = w.depthVal p + 1 := rfl

@[simp, grind =] lemma depthVal_max (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.max w₁ w₂).depthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

@[simp, grind =] lemma depthVal_min (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.min w₁ w₂).depthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

@[simp, grind =] lemma depthVal_gt (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.gt w₁ w₂).depthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

/-- Multiplicative depth of a stage-$k$ arithmetic gate: only `mul` increments by $1$. -/
@[expose]
def mulDepthVal (prev : Fin k → ℕ) : Gate α k → ℕ
  | .mul w₁ w₂ => Max.max (w₁.depthVal prev) (w₂.depthVal prev) + 1
  | .add w₁ w₂ | .sub w₁ w₂ | .max w₁ w₂ | .min w₁ w₂ | .gt w₁ w₂ =>
    Max.max (w₁.depthVal prev) (w₂.depthVal prev)
  | .constMul _ w => w.depthVal prev

@[simp, grind =] lemma mulDepthVal_add (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.add w₁ w₂).mulDepthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) := rfl

@[simp, grind =] lemma mulDepthVal_sub (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.sub w₁ w₂).mulDepthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) := rfl

@[simp, grind =] lemma mulDepthVal_mul (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.mul w₁ w₂).mulDepthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) + 1 := rfl

@[simp, grind =] lemma mulDepthVal_constMul (p : Fin k → ℕ) (c : ℚ) (w : Wire α k) :
    (Gate.constMul c w).mulDepthVal p = w.depthVal p := rfl

@[simp, grind =] lemma mulDepthVal_max (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.max w₁ w₂).mulDepthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) := rfl

@[simp, grind =] lemma mulDepthVal_min (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.min w₁ w₂).mulDepthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) := rfl

@[simp, grind =] lemma mulDepthVal_gt (p : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.gt w₁ w₂).mulDepthVal p = Max.max (w₁.depthVal p) (w₂.depthVal p) := rfl

/-- Multiplicative depth of a gate never exceeds its combinational depth. -/
lemma mulDepthVal_le_depthVal {p₁ p₂ : Fin k → ℕ} (hp : ∀ j, p₁ j ≤ p₂ j) (g : Gate α k) :
    g.mulDepthVal p₁ ≤ g.depthVal p₂ := by
  have hw : ∀ w : Wire α k, w.depthVal p₁ ≤ w.depthVal p₂ := fun w ↦ by
    cases w with
    | const _ => exact le_rfl
    | input _ => exact le_rfl
    | gate j => exact hp j
  cases g with
  | constMul _ w => exact Nat.le_succ_of_le (hw w)
  | mul w₁ w₂ => exact Nat.add_le_add_right (max_le_max (hw w₁) (hw w₂)) 1
  | add w₁ w₂ | sub w₁ w₂ | max w₁ w₂ | min w₁ w₂ | gt w₁ w₂ =>
    exact Nat.le_succ_of_le (max_le_max (hw w₁) (hw w₂))

/-- Predicate stating that all rational constants inside gate `g` have numerator and denominator
bounded by $M \in \mathbb{N}$. -/
def HasRatBound (M : ℕ) : Gate α k → Prop
  | .constMul c w => c.num.natAbs ≤ M ∧ c.den ≤ M ∧ w.HasRatBound M
  | .add w₁ w₂ | .sub w₁ w₂ | .mul w₁ w₂ | .max w₁ w₂ | .min w₁ w₂ | .gt w₁ w₂ =>
    w₁.HasRatBound M ∧ w₂.HasRatBound M

end EvaluationAndDepth

end Gate

/-! ### Straight-Line Arithmetic Circuits -/

/-- A straight-line arithmetic circuit over input variable type $\alpha$. -/
@[ext]
structure Circuit (α : Type*) where
  /-- Total number of internal arithmetic gates in the circuit. -/
  size : ℕ
  /-- Dependent sequence of internal arithmetic gates. -/
  gates : (k : Fin size) → Gate α k.val
  /-- Terminal output wire drawn at stage `size`. -/
  output : Wire α size

namespace Circuit

section EvaluationAndDepth

variable {α : Type*}

instance instNontrivial : Nontrivial (Circuit α) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const 0⟩, ⟨1, fun _ ↦ .add (.const 0) (.const 0), .const 0⟩,
    fun h ↦ Nat.zero_ne_one (congrArg size h)⟩⟩

/-- Real value computed at internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$. -/
noncomputable def gateValReal (C : Circuit α) (v : α → ℝ) (k : Fin C.size) : ℝ :=
  (C.gates k).evalValReal v
    (fun j : Fin k.val ↦ C.gateValReal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `gateValReal`. -/
lemma gateValReal_eq (C : Circuit α) (v : α → ℝ) (k : Fin C.size) :
    C.gateValReal v k = (C.gates k).evalValReal v
      (fun j : Fin k.val ↦ C.gateValReal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateValReal]

/-- Real value carried by a stage-$k$ wire ($k \le C.\mathrm{size}$) in circuit $C$. -/
@[expose]
noncomputable def wireValReal (C : Circuit α) (v : α → ℝ) {k : ℕ} (hk : k ≤ C.size)
    (w : Wire α k) : ℝ :=
  w.evalVal v (fun j : Fin k ↦ C.gateValReal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

@[simp, grind =] lemma wireValReal_const (C : Circuit α) (v : α → ℝ) {k : ℕ} (hk : k ≤ C.size)
    (q : ℚ) : C.wireValReal v hk (.const q) = (q : ℝ) := rfl

@[simp, grind =] lemma wireValReal_input (C : Circuit α) (v : α → ℝ) {k : ℕ} (hk : k ≤ C.size)
    (x : α) : C.wireValReal v hk (.input x) = v x := rfl

@[simp, grind =] lemma wireValReal_gate (C : Circuit α) (v : α → ℝ) {k : ℕ} (hk : k ≤ C.size)
    (j : Fin k) :
    C.wireValReal v hk (.gate j) = C.gateValReal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Real output value computed by arithmetic circuit $C$ at $v : \alpha \to \mathbb{R}$. -/
noncomputable def evalReal (C : Circuit α) (v : α → ℝ) : ℝ := C.wireValReal v le_rfl C.output

/-- Rational value computed at internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$. -/
def gateValRat (C : Circuit α) (v : α → ℚ) (k : Fin C.size) : ℚ :=
  (C.gates k).evalValRat v (fun j : Fin k.val ↦ C.gateValRat v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `gateValRat`. -/
lemma gateValRat_eq (C : Circuit α) (v : α → ℚ) (k : Fin C.size) :
    C.gateValRat v k = (C.gates k).evalValRat v
      (fun j : Fin k.val ↦ C.gateValRat v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateValRat]

/-- Rational value carried by a stage-$k$ wire ($k \le C.\mathrm{size}$) in circuit $C$. -/
@[expose]
def wireValRat (C : Circuit α) (v : α → ℚ) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℚ :=
  w.evalVal v (fun j : Fin k ↦ C.gateValRat v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

@[simp, grind =] lemma wireValRat_const (C : Circuit α) (v : α → ℚ) {k : ℕ} (hk : k ≤ C.size)
    (q : ℚ) : C.wireValRat v hk (.const q) = q := Rat.cast_id q

@[simp, grind =] lemma wireValRat_input (C : Circuit α) (v : α → ℚ) {k : ℕ} (hk : k ≤ C.size)
    (x : α) : C.wireValRat v hk (.input x) = v x := rfl

@[simp, grind =] lemma wireValRat_gate (C : Circuit α) (v : α → ℚ) {k : ℕ} (hk : k ≤ C.size)
    (j : Fin k) :
    C.wireValRat v hk (.gate j) = C.gateValRat v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Rational output value computed by arithmetic circuit $C$ at $v : \alpha \to \mathbb{Q}$. -/
def evalRat (C : Circuit α) (v : α → ℚ) : ℚ := C.wireValRat v le_rfl C.output

/-- Real gate evaluation on rational-cast inputs agrees with the real cast of rational gate
evaluation. -/
lemma gateValReal_ratCast (C : Circuit α) (v : α → ℚ) (k : Fin C.size) :
    C.gateValReal (fun x ↦ (v x : ℝ)) k = ((C.gateValRat v k : ℚ) : ℝ) := by
  obtain ⟨n, hn⟩ := k
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateValReal_eq, gateValRat_eq, ← Gate.evalValReal_ratCast]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)

/-- On rational inputs $v : \alpha \to \mathbb{Q}$, real circuit evaluation coincides with the
canonical real cast of exact rational circuit evaluation. -/
theorem evalReal_ratCast (C : Circuit α) (v : α → ℚ) :
    C.evalReal (fun x ↦ (v x : ℝ)) = ((C.evalRat v : ℚ) : ℝ) := by
  rw [evalReal, wireValReal, evalRat, wireValRat, ← Wire.evalVal_ratCast]
  congr 1; ext j; exact C.gateValReal_ratCast v j

/-- Combinational depth of internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$. -/
def gateDepth (C : Circuit α) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `gateDepth`. -/
lemma gateDepth_eq (C : Circuit α) (k : Fin C.size) :
    C.gateDepth k = (C.gates k).depthVal
      (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateDepth]

/-- Combinational depth of a stage-$k$ wire ($k \le C.\mathrm{size}$) in arithmetic circuit $C$. -/
@[expose]
def wireDepth (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

@[simp, grind =] lemma wireDepth_const (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (q : ℚ) :
    C.wireDepth hk (.const q) = 0 := rfl

@[simp, grind =] lemma wireDepth_input (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (x : α) :
    C.wireDepth hk (.input x) = 0 := rfl

@[simp, grind =] lemma wireDepth_gate (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (j : Fin k) :
    C.wireDepth hk (.gate j) = C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Combinational depth of arithmetic circuit $C$. -/
def depth (C : Circuit α) : ℕ := C.wireDepth le_rfl C.output

/-- Internal gate depth is bounded above by `k.val + 1`. -/
lemma gateDepth_le_val_add_one (C : Circuit α) (k : Fin C.size) : C.gateDepth k ≤ k.val + 1 := by
  obtain ⟨n, hn⟩ := k
  induction n using Nat.strongRecOn with
  | ind m ih =>
    have hwire : ∀ w : Wire α m,
        w.depthVal (fun j : Fin m ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt hn⟩) ≤ m :=
      fun w ↦ by
        cases w with
        | const _ => exact Nat.zero_le _
        | input _ => exact Nat.zero_le _
        | gate j =>
          simp only [Wire.depthVal_gate]
          have hj := ih j.val j.isLt (Nat.lt_trans j.isLt hn); dsimp only at hj; omega
    rw [gateDepth_eq]
    cases C.gates ⟨m, hn⟩ with
    | constMul _ w => exact Nat.add_le_add_right (hwire w) 1
    | add w₁ w₂ | sub w₁ w₂ | mul w₁ w₂ | max w₁ w₂ | min w₁ w₂ | gt w₁ w₂ =>
      exact Nat.add_le_add_right (max_le (hwire w₁) (hwire w₂)) 1

/-- Combinational depth never exceeds the circuit size. -/
lemma depth_le_size (C : Circuit α) : C.depth ≤ C.size := by
  rw [depth]
  cases C.output with
  | const _ | input _ => exact Nat.zero_le _
  | gate j => rw [wireDepth_gate]; exact le_trans (C.gateDepth_le_val_add_one j) j.isLt

/-- Multiplicative depth (`×`-gate depth) of internal gate `k`. -/
def gateMulDepth (C : Circuit α) (k : Fin C.size) : ℕ :=
  (C.gates k).mulDepthVal
    (fun j : Fin k.val ↦ C.gateMulDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `gateMulDepth`. -/
lemma gateMulDepth_eq (C : Circuit α) (k : Fin C.size) :
    C.gateMulDepth k = (C.gates k).mulDepthVal
      (fun j : Fin k.val ↦ C.gateMulDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateMulDepth]

/-- Multiplicative depth of a stage-$k$ wire ($k \le C.\mathrm{size}$) in $C$. -/
@[expose]
def wireMulDepth (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateMulDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

@[simp, grind =] lemma wireMulDepth_const (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (q : ℚ) :
    C.wireMulDepth hk (.const q) = 0 := rfl

@[simp, grind =] lemma wireMulDepth_input (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (x : α) :
    C.wireMulDepth hk (.input x) = 0 := rfl

@[simp, grind =] lemma wireMulDepth_gate (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (j : Fin k) :
    C.wireMulDepth hk (.gate j) = C.gateMulDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Multiplicative depth (`×`-gate depth) of arithmetic circuit $C$. -/
def mulDepth (C : Circuit α) : ℕ := C.wireMulDepth le_rfl C.output

/-- Multiplicative depth of an internal gate never exceeds its combinational depth. -/
lemma gateMulDepth_le_gateDepth (C : Circuit α) (k : Fin C.size) :
    C.gateMulDepth k ≤ C.gateDepth k := by
  obtain ⟨n, hn⟩ := k
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateMulDepth_eq, gateDepth_eq]
    exact Gate.mulDepthVal_le_depthVal (fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hn)) _

/-- Multiplicative depth never exceeds the circuit size. -/
lemma mulDepth_le_size (C : Circuit α) : C.mulDepth ≤ C.size := by
  refine le_trans ?_ C.depth_le_size
  rw [mulDepth, depth]
  cases C.output with
  | const _ | input _ => exact le_rfl
  | gate j => exact C.gateMulDepth_le_gateDepth j

/-- Predicate stating that all rational constants inside circuit `C` have numerator and denominator
bounded by $M \in \mathbb{N}$. -/
def HasConstBound (C : Circuit α) (M : ℕ) : Prop :=
  (∀ k : Fin C.size, (C.gates k).HasRatBound M) ∧ C.output.HasRatBound M

lemma hasConstBound_iff {C : Circuit α} {M : ℕ} :
    C.HasConstBound M ↔
      (∀ k : Fin C.size, (C.gates k).HasRatBound M) ∧ C.output.HasRatBound M := Iff.rfl

end EvaluationAndDepth

end Circuit

/-! ### Well-Behaved Arithmetic Circuits -/

/-- An arithmetic circuit $C$ is $B$-well-behaved if
$2^{C.\mathrm{mulDepth}} \le B(C.\mathrm{size} + 2)$. -/
def IsWellBehaved {α : Type*} (B : ℕ) (C : Circuit α) : Prop :=
  2 ^ C.mulDepth ≤ B * (C.size + 2)

lemma isWellBehaved_iff {α : Type*} {B : ℕ} {C : Circuit α} :
    IsWellBehaved B C ↔ 2 ^ C.mulDepth ≤ B * (C.size + 2) := Iff.rfl

/-- Monotonicity of `IsWellBehaved` in the parameter $B$. -/
@[gcongr]
lemma IsWellBehaved.mono {α : Type*} {B₁ B₂ : ℕ} {C : Circuit α}
    (h : IsWellBehaved B₁ C) (hB : B₁ ≤ B₂) : IsWellBehaved B₂ C :=
  le_trans h (Nat.mul_le_mul_right _ hB)

/-- Explicit $m$-gate repeated-squaring circuit over `Fin 2` computing $v(0)^{2^m}$. -/
def repeatedSquareCircuit (m : ℕ) : Circuit (Fin 2) where
  size := m
  gates k :=
    if hk : k.val = 0 then .mul (.input 0) (.input 0)
    else .mul (.gate ⟨k.val - 1, by have := k.isLt; omega⟩)
      (.gate ⟨k.val - 1, by have := k.isLt; omega⟩)
  output := if hm : m = 0 then .input 0 else .gate ⟨m - 1, Nat.pred_lt hm⟩

/-- Each internal gate `k` of `repeatedSquareCircuit m` has multiplicative depth `k.val + 1`. -/
lemma gateMulDepth_repeatedSquareCircuit (m : ℕ) (k : Fin (repeatedSquareCircuit m).size) :
    (repeatedSquareCircuit m).gateMulDepth k = k.val + 1 := by
  obtain ⟨n, hn⟩ := k
  induction n using Nat.strongRecOn with
  | ind r ih =>
    rw [Circuit.gateMulDepth_eq]
    change Gate.mulDepthVal _ (if hr : r = 0 then _ else _) = r + 1
    split_ifs with hr0
    · simp [hr0]
    · simp only [Gate.mulDepthVal_mul, Wire.depthVal_gate, max_self]
      have hprev := ih (r - 1) (Nat.pred_lt hr0) (Nat.lt_trans (Nat.pred_lt hr0) hn)
      dsimp only at hprev; rw [hprev]; omega

/-- The multiplicative depth of `repeatedSquareCircuit m` is `m`. -/
@[simp] lemma mulDepth_repeatedSquareCircuit (m : ℕ) :
    (repeatedSquareCircuit m).mulDepth = m := by
  rw [Circuit.mulDepth]
  change (repeatedSquareCircuit m).wireMulDepth le_rfl
    (if hm : m = 0 then .input 0 else .gate ⟨m - 1, Nat.pred_lt hm⟩) = m
  split_ifs with hm0
  · subst hm0; rfl
  · rw [Circuit.wireMulDepth_gate, gateMulDepth_repeatedSquareCircuit]; dsimp only; omega

/-- Rational evaluation of `repeatedSquareCircuit m` yields `v 0 ^ (2 ^ m)`. -/
lemma evalRat_repeatedSquareCircuit (m : ℕ) (v : Fin 2 → ℚ) :
    (repeatedSquareCircuit m).evalRat v = (v 0) ^ (2 ^ m) := by
  have hgate : ∀ (k : Fin (repeatedSquareCircuit m).size),
      (repeatedSquareCircuit m).gateValRat v k = (v 0) ^ (2 ^ (k.val + 1)) := by
    intro ⟨n, hn⟩
    induction n using Nat.strongRecOn with
    | ind r ih =>
      rw [Circuit.gateValRat_eq]; change Gate.evalValRat v _ (if hr : r = 0 then _ else _) = _
      split_ifs with hr0
      · simp [hr0, pow_two]
      · simp only [Gate.evalValRat_mul, Wire.evalVal_gate]
        have hprev := ih (r - 1) (Nat.pred_lt hr0) (Nat.lt_trans (Nat.pred_lt hr0) hn)
        dsimp only at hprev
        rw [hprev, ← pow_add, show r - 1 + 1 = r by omega, ← two_mul, ← pow_succ']
  rw [Circuit.evalRat]
  change (repeatedSquareCircuit m).wireValRat v le_rfl
    (if hm : m = 0 then .input 0 else .gate ⟨m - 1, Nat.pred_lt hm⟩) = _
  split_ifs with hm0
  · subst hm0; simp
  · rw [Circuit.wireValRat_gate, hgate]; congr 2; dsimp only; omega

/-- For every $B \in \mathbb{N}$, repeated squaring furnishes a circuit over `Fin 2` failing
`IsWellBehaved B`. -/
theorem forall_exists_not_isWellBehaved (B : ℕ) :
    ∃ C : Circuit (Fin 2), ¬ IsWellBehaved B C := by
  have hpow : ∀ n : ℕ, n * (n + 6) < 2 ^ (n + 4) := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      by_cases hn : n < 3
      · have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hn' with rfl | rfl | rfl <;> decide
      · have hle : 2 * n + 7 ≤ n * (n + 6) := by
          have := Nat.mul_le_mul_right (n + 6) (show 3 ≤ n by omega); omega
        have hexp : 2 ^ (n + 1 + 4) = 2 ^ (n + 4) + 2 ^ (n + 4) := by
          rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ, mul_two]
        have hstep : (n + 1) * (n + 1 + 6) = n * (n + 6) + (2 * n + 7) := by ring
        omega
  refine ⟨repeatedSquareCircuit (B + 4), ?_⟩
  rw [isWellBehaved_iff, mulDepth_repeatedSquareCircuit]
  have hlt := hpow B
  change ¬ (2 ^ (B + 4) ≤ B * (B + 4 + 2)); rw [show B + 4 + 2 = B + 6 by omega]; omega

/-- For every $B \ge 1$, there exists a $B$-well-behaved arithmetic circuit over any input type
$\alpha$. -/
lemma exists_isWellBehaved {α : Type*} {B : ℕ} (hB : 1 ≤ B) :
    ∃ C : Circuit α, IsWellBehaved B C :=
  ⟨⟨0, fun k ↦ Fin.elim0 k, .const 0⟩, by
    rw [isWellBehaved_iff, Circuit.mulDepth]
    dsimp only
    rw [Circuit.wireMulDepth_const, pow_zero, zero_add]
    omega⟩

/-! ### Rational Growth Bounds under Multiplicative Depth -/

section GrowthBounds

variable {α : Type*}

private lemma rat_abs_le_natAbs {q : ℚ} {M : ℕ} (hq : q.num.natAbs ≤ M) : |q| ≤ (M : ℚ) := by
  have hnum : (|q.num| : ℚ) ≤ (M : ℚ) := by
    have h1 : ((q.num.natAbs : ℤ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hq
    rwa [← Int.abs_eq_natAbs, Int.cast_abs] at h1
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hden_abs : |(q.den : ℚ)| = (q.den : ℚ) := abs_of_pos (Nat.cast_pos.mpr q.den_pos)
  have hq_abs : |q| = (|q.num| : ℚ) / (q.den : ℚ) := by
    nth_rw 1 [← q.num_div_den]; rw [abs_div, hden_abs]
  rw [hq_abs]
  exact le_trans (div_le_div_of_nonneg_left (by positivity) zero_lt_one hden) (by simpa using hnum)

private lemma pow_mul_two_pow_le {M : ℚ} (hM : 1 ≤ M) {d₁ d₂ e₁ e₂ : ℕ}
    (hd : d₁ ≤ d₂) (he : e₁ ≤ e₂) : M ^ ((e₁ + 1) * 2 ^ d₁) ≤ M ^ ((e₂ + 1) * 2 ^ d₂) :=
  pow_le_pow_right₀ hM
    (Nat.mul_le_mul (Nat.add_le_add_right he 1) (Nat.pow_le_pow_right (by decide) hd))

private lemma mul_pow_step {M : ℚ} (hM1 : 1 ≤ M) {c : ℚ} (hc : c ≤ M) {d md : ℕ} :
    c * M ^ ((d + 1) * 2 ^ md) ≤ M ^ ((d + 1 + 1) * 2 ^ md) := by
  calc c * M ^ ((d + 1) * 2 ^ md) ≤ M * M ^ ((d + 1) * 2 ^ md) := by gcongr
    _ = M ^ ((d + 1) * 2 ^ md + 1) := by rw [← pow_succ']
    _ ≤ M ^ ((d + 1 + 1) * 2 ^ md) := by
        refine pow_le_pow_right₀ hM1 ?_
        have hpow : 1 ≤ 2 ^ md := Nat.one_le_two_pow
        rw [Nat.add_mul (d + 1) 1, one_mul]; omega

private lemma rat_abs_eval_bound (C : Circuit α) (v : α → ℚ) {M : ℕ} (hM : 2 ≤ M)
    (hC : C.HasConstBound M) (hv : ∀ x, |v x| ≤ (M : ℚ)) :
    ∀ k : Fin C.size,
      |C.gateValRat v k| ≤ (M : ℚ) ^ ((C.gateDepth k + 1) * 2 ^ C.gateMulDepth k) := by
  have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast le_trans (by decide) hM
  have hM2 : (2 : ℚ) ≤ M := by exact_mod_cast hM
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind m ih =>
    have hwire : ∀ (d md : ℕ) (w : Wire α m), w.HasRatBound M →
        C.wireDepth hn.le w ≤ d → C.wireMulDepth hn.le w ≤ md →
        |C.wireValRat v hn.le w| ≤ (M : ℚ) ^ ((d + 1) * 2 ^ md) := by
      intro d md w hw hwd hwmd
      cases w with
      | const q =>
        rw [Wire.hasRatBound_const_iff] at hw
        calc |C.wireValRat v hn.le (.const q)| = |q| := by simp
          _ ≤ (M : ℚ) := rat_abs_le_natAbs hw.1
          _ = (M : ℚ) ^ ((0 + 1) * 2 ^ 0) := by simp
          _ ≤ (M : ℚ) ^ ((d + 1) * 2 ^ md) :=
            pow_mul_two_pow_le hM1 (Nat.zero_le md) (Nat.zero_le d)
      | input x =>
        calc |C.wireValRat v hn.le (.input x)| = |v x| := by simp
          _ ≤ (M : ℚ) := hv x
          _ = (M : ℚ) ^ ((0 + 1) * 2 ^ 0) := by simp
          _ ≤ (M : ℚ) ^ ((d + 1) * 2 ^ md) :=
            pow_mul_two_pow_le hM1 (Nat.zero_le md) (Nat.zero_le d)
      | gate j =>
        simp only [Circuit.wireDepth_gate, Circuit.wireMulDepth_gate,
          Circuit.wireValRat_gate] at hwd hwmd ⊢
        exact le_trans (ih j.val j.isLt (Nat.lt_trans j.isLt hn))
          (pow_mul_two_pow_le hM1 hwmd hwd)
    have hpair : ∀ (w₁ w₂ : Wire α m), w₁.HasRatBound M → w₂.HasRatBound M →
        let d := Max.max (C.wireDepth hn.le w₁) (C.wireDepth hn.le w₂)
        let md := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
        |C.wireValRat v hn.le w₁| ≤ (M : ℚ) ^ ((d + 1) * 2 ^ md) ∧
          |C.wireValRat v hn.le w₂| ≤ (M : ℚ) ^ ((d + 1) * 2 ^ md) := fun w₁ w₂ h1 h2 ↦
      ⟨hwire _ _ w₁ h1 (le_max_left _ _) (le_max_left _ _),
        hwire _ _ w₂ h2 (le_max_right _ _) (le_max_right _ _)⟩
    have hgate_b := hC.1 ⟨m, hn⟩
    rw [Circuit.gateValRat_eq, Circuit.gateDepth_eq, Circuit.gateMulDepth_eq]
    cases hg : C.gates ⟨m, hn⟩ with
    | add w₁ w₂ =>
      rw [hg] at hgate_b; obtain ⟨h1, h2⟩ := hpair w₁ w₂ hgate_b.1 hgate_b.2
      exact le_trans (abs_add_le _ _) (le_trans (add_le_add h1 h2) (by
        rw [← two_mul]; exact mul_pow_step hM1 hM2))
    | sub w₁ w₂ =>
      rw [hg] at hgate_b; obtain ⟨h1, h2⟩ := hpair w₁ w₂ hgate_b.1 hgate_b.2
      exact le_trans (abs_sub _ _) (le_trans (add_le_add h1 h2) (by
        rw [← two_mul]; exact mul_pow_step hM1 hM2))
    | constMul c w =>
      rw [hg] at hgate_b
      simp only [Gate.evalValRat_constMul, Gate.depthVal_constMul, Gate.mulDepthVal_constMul,
        abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left
        (hwire _ _ w hgate_b.2.2 le_rfl le_rfl) (abs_nonneg _))
        (mul_pow_step hM1 (rat_abs_le_natAbs hgate_b.1))
    | max w₁ w₂ =>
      rw [hg] at hgate_b
      let d := Max.max (C.wireDepth hn.le w₁) (C.wireDepth hn.le w₂)
      let md := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      obtain ⟨h1, h2⟩ := hpair w₁ w₂ hgate_b.1 hgate_b.2
      have hm : |Max.max (C.wireValRat v hn.le w₁) (C.wireValRat v hn.le w₂)| ≤
          (M : ℚ) ^ ((d + 1) * 2 ^ md) := by
        rw [abs_le]; exact ⟨le_max_of_le_left (neg_le_of_abs_le h1),
          max_le (le_of_abs_le h1) (le_of_abs_le h2)⟩
      exact le_trans hm (pow_mul_two_pow_le hM1 le_rfl (Nat.le_succ _))
    | min w₁ w₂ =>
      rw [hg] at hgate_b
      let d := Max.max (C.wireDepth hn.le w₁) (C.wireDepth hn.le w₂)
      let md := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      obtain ⟨h1, h2⟩ := hpair w₁ w₂ hgate_b.1 hgate_b.2
      have hm : |Min.min (C.wireValRat v hn.le w₁) (C.wireValRat v hn.le w₂)| ≤
          (M : ℚ) ^ ((d + 1) * 2 ^ md) := by
        rw [abs_le]; exact ⟨le_min (neg_le_of_abs_le h1) (neg_le_of_abs_le h2),
          min_le_of_left_le (le_of_abs_le h1)⟩
      exact le_trans hm (pow_mul_two_pow_le hM1 le_rfl (Nat.le_succ _))
    | gt w₁ w₂ =>
      simp only [Gate.evalValRat_gt, Gate.depthVal_gt, Gate.mulDepthVal_gt]
      have hgt :
          |if C.wireValRat v hn.le w₁ > C.wireValRat v hn.le w₂ then (1 : ℚ) else 0| ≤
            (M : ℚ) := by split_ifs <;> simp [hM1, zero_le_one.trans hM1]
      exact le_trans hgt (by
        calc (M : ℚ) = (M : ℚ) ^ ((0 + 1) * 2 ^ 0) := by simp
          _ ≤ _ := pow_mul_two_pow_le hM1 (Nat.zero_le _) (Nat.zero_le _))
    | mul w₁ w₂ =>
      rw [hg] at hgate_b
      let d := Max.max (C.wireDepth hn.le w₁) (C.wireDepth hn.le w₂)
      let md := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      obtain ⟨h1, h2⟩ := hpair w₁ w₂ hgate_b.1 hgate_b.2
      simp only [Gate.evalValRat_mul, Gate.depthVal_mul, Gate.mulDepthVal_mul, abs_mul]
      calc |C.wireValRat v hn.le w₁| * |C.wireValRat v hn.le w₂|
          ≤ (M : ℚ) ^ ((d + 1) * 2 ^ md) * (M : ℚ) ^ ((d + 1) * 2 ^ md) := by gcongr
        _ = (M : ℚ) ^ ((d + 1) * 2 ^ (md + 1)) := by
            rw [← pow_add, pow_succ, mul_two]; congr 1; ring
        _ ≤ _ := pow_mul_two_pow_le hM1 le_rfl (Nat.le_succ _)

/-- Rational value magnitude bound under multiplicative depth. -/
theorem evalRat_abs_le (C : Circuit α) (v : α → ℚ) {M : ℕ} (hM : 2 ≤ M)
    (hC : C.HasConstBound M) (hv : ∀ x, |v x| ≤ (M : ℚ)) :
    |C.evalRat v| ≤ (M : ℚ) ^ ((C.depth + 1) * 2 ^ C.mulDepth) := by
  rw [Circuit.evalRat, Circuit.depth, Circuit.mulDepth]
  cases ho : C.output with
  | const q =>
    have hq := hC.2; rw [ho, Wire.hasRatBound_const_iff] at hq
    simpa [Circuit.wireValRat_const] using rat_abs_le_natAbs hq.1
  | input x => simpa [Circuit.wireValRat_input] using hv x
  | gate j =>
    simpa [Circuit.wireValRat_gate, Circuit.wireDepth_gate, Circuit.wireMulDepth_gate] using
      rat_abs_eval_bound C v hM hC hv j

private def wireDenProd {k : ℕ} (v : α → ℚ) : Wire α k → ℕ
  | .const q => q.den
  | .input x => (v x).den
  | .gate _ => 1

private lemma one_le_wireDenProd {k : ℕ} (v : α → ℚ) (w : Wire α k) :
    1 ≤ wireDenProd v w := by
  cases w with
  | const q => exact q.den_pos
  | input x => exact (v x).den_pos
  | gate _ => exact le_rfl

private lemma wireDenProd_le {k : ℕ} (v : α → ℚ) (w : Wire α k) {M : ℕ} (hM : 1 ≤ M)
    (hw : w.HasRatBound M) (hv : ∀ x, (v x).den ≤ M) : wireDenProd v w ≤ M := by
  cases w with
  | const _ => exact hw.2
  | input x => exact hv x
  | gate _ => exact hM

private def gateDenProd {k : ℕ} (v : α → ℚ) : Gate α k → ℕ
  | .constMul c w => c.den * wireDenProd v w
  | .add w₁ w₂ | .sub w₁ w₂ | .mul w₁ w₂ | .max w₁ w₂ | .min w₁ w₂ | .gt w₁ w₂ =>
    wireDenProd v w₁ * wireDenProd v w₂

private lemma one_le_gateDenProd {k : ℕ} (v : α → ℚ) (g : Gate α k) : 1 ≤ gateDenProd v g := by
  cases g with
  | constMul c w => exact Nat.mul_pos c.den_pos (one_le_wireDenProd v w)
  | add w₁ w₂ | sub w₁ w₂ | mul w₁ w₂ | max w₁ w₂ | min w₁ w₂ | gt w₁ w₂ =>
    exact Nat.mul_pos (one_le_wireDenProd v w₁) (one_le_wireDenProd v w₂)

private lemma gateDenProd_le {k : ℕ} (v : α → ℚ) (g : Gate α k) {M : ℕ} (hM : 1 ≤ M)
    (hg : g.HasRatBound M) (hv : ∀ x, (v x).den ≤ M) : gateDenProd v g ≤ M ^ 2 := by
  rw [sq]
  cases g with
  | constMul _ w => exact Nat.mul_le_mul hg.2.1 (wireDenProd_le v w hM hg.2.2 hv)
  | add w₁ w₂ | sub w₁ w₂ | mul w₁ w₂ | max w₁ w₂ | min w₁ w₂ | gt w₁ w₂ =>
    exact Nat.mul_le_mul (wireDenProd_le v w₁ hM hg.1 hv) (wireDenProd_le v w₂ hM hg.2 hv)

private def prefixDenProd (C : Circuit α) (v : α → ℚ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    prefixDenProd C v n * if hn : n < C.size then gateDenProd v (C.gates ⟨n, hn⟩) else 1

private lemma one_le_prefixDenProd (C : Circuit α) (v : α → ℚ) (n : ℕ) :
    1 ≤ prefixDenProd C v n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    dsimp only [prefixDenProd]; split_ifs
    · exact Nat.mul_pos ih (one_le_gateDenProd v _)
    · exact Nat.mul_pos ih Nat.zero_lt_one

private lemma prefixDenProd_dvd_of_le (C : Circuit α) (v : α → ℚ) {m n : ℕ} (hmn : m ≤ n) :
    prefixDenProd C v m ∣ prefixDenProd C v n := by
  induction hmn with
  | refl => exact dvd_rfl
  | step _ ih => exact dvd_trans ih (dvd_mul_right _ _)

private lemma prefixDenProd_le (C : Circuit α) (v : α → ℚ) {M : ℕ} (hM : 1 ≤ M)
    (hC : ∀ k : Fin C.size, (C.gates k).HasRatBound M) (hv : ∀ x, (v x).den ≤ M) (n : ℕ) :
    prefixDenProd C v n ≤ M ^ (2 * n) := by
  induction n with
  | zero => simp [prefixDenProd]
  | succ n ih =>
    dsimp only [prefixDenProd]; rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    refine Nat.mul_le_mul ih ?_; split_ifs with hn
    · exact gateDenProd_le v (C.gates ⟨n, hn⟩) hM (hC ⟨n, hn⟩) hv
    · exact Nat.one_le_pow _ _ hM

private lemma exists_int_mul_of_dvd {D₁ D₂ : ℕ} {q : ℚ}
    (hdvd : D₁ ∣ D₂) (hq : ∃ z : ℤ, (D₁ : ℚ) * q = (z : ℚ)) :
    ∃ z : ℤ, (D₂ : ℚ) * q = (z : ℚ) := by
  rcases hdvd with ⟨t, rfl⟩; rcases hq with ⟨z, hz⟩
  refine ⟨z * (t : ℤ), ?_⟩; rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc ((D₁ : ℚ) * (t : ℚ)) * q = (t : ℚ) * ((D₁ : ℚ) * q) := by ring
    _ = (z : ℚ) * (t : ℚ) := by rw [hz]; ring

private lemma pow_dvd_pow_of_dvd_le {a b m n : ℕ} (hab : a ∣ b) (hmn : m ≤ n) :
    a ^ m ∣ b ^ n := by
  refine dvd_trans (Nat.pow_dvd_pow a hmn) ?_
  rcases hab with ⟨t, rfl⟩; rw [mul_pow]; exact dvd_mul_right _ _

private lemma rat_den_mul_self (q : ℚ) : ((q.den : ℕ) : ℚ) * q = (q.num : ℚ) := by
  nth_rw 2 [← q.num_div_den]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)

private lemma exists_int_mul_gate (C : Circuit α) (v : α → ℚ) (k : Fin C.size) :
    ∃ z : ℤ, ((prefixDenProd C v (k.val + 1) ^ 2 ^ C.gateMulDepth k : ℕ) : ℚ) *
      C.gateValRat v k = (z : ℚ) := by
  obtain ⟨n, hn⟩ := k
  induction n using Nat.strongRecOn with
  | ind m ih =>
    have hwire_int : ∀ (w : Wire α m) (d D : ℕ),
        wireDenProd v w ∣ D → prefixDenProd C v m ∣ D → C.wireMulDepth hn.le w ≤ d →
        ∃ z : ℤ, ((D ^ 2 ^ d : ℕ) : ℚ) * C.wireValRat v hn.le w = (z : ℚ) := by
      intro w d D hwD hPD hwd
      cases w with
      | const q =>
        exact exists_int_mul_of_dvd
          (dvd_trans hwD (dvd_pow_self D (Nat.ne_of_gt (Nat.one_le_two_pow (n := d)))))
          ⟨q.num, rat_den_mul_self q⟩
      | input x =>
        exact exists_int_mul_of_dvd
          (dvd_trans hwD (dvd_pow_self D (Nat.ne_of_gt (Nat.one_le_two_pow (n := d)))))
          ⟨(v x).num, rat_den_mul_self (v x)⟩
      | gate j =>
        simp only [Circuit.wireMulDepth_gate, Circuit.wireValRat_gate] at hwd ⊢
        exact exists_int_mul_of_dvd (pow_dvd_pow_of_dvd_le
          (dvd_trans (prefixDenProd_dvd_of_le C v j.isLt) hPD)
          (Nat.pow_le_pow_right Nat.zero_lt_two hwd)) (ih j.val j.isLt (Nat.lt_trans j.isLt hn))
    let D := prefixDenProd C v (m + 1)
    have hD_eq : D = prefixDenProd C v m * gateDenProd v (C.gates ⟨m, hn⟩) := by
      simp [D, prefixDenProd, hn]
    have hPD : prefixDenProd C v m ∣ D := ⟨_, hD_eq⟩
    have hgD : gateDenProd v (C.gates ⟨m, hn⟩) ∣ D := ⟨_, by rw [hD_eq, mul_comm]⟩
    have hpair : ∀ (w₁ w₂ : Wire α m), wireDenProd v w₁ ∣ D → wireDenProd v w₂ ∣ D →
        let d := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
        (∃ z₁ : ℤ, ((D ^ 2 ^ d : ℕ) : ℚ) * C.wireValRat v hn.le w₁ = (z₁ : ℚ)) ∧
          (∃ z₂ : ℤ, ((D ^ 2 ^ d : ℕ) : ℚ) * C.wireValRat v hn.le w₂ = (z₂ : ℚ)) :=
      fun w₁ w₂ hw1 hw2 ↦
        ⟨hwire_int w₁ _ D hw1 hPD (le_max_left _ _), hwire_int w₂ _ D hw2 hPD (le_max_right _ _)⟩
    rw [Circuit.gateValRat_eq, Circuit.gateMulDepth_eq]
    cases hg : C.gates ⟨m, hn⟩ with
    | add w₁ w₂ =>
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hpair w₁ w₂
        (dvd_trans (by simp [gateDenProd, hg]) hgD) (dvd_trans (by simp [gateDenProd, hg]) hgD)
      refine ⟨z₁ + z₂, ?_⟩
      let d := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      simp only [Gate.evalValRat_add, Gate.mulDepthVal_add]
      change ((D ^ 2 ^ d : ℕ) : ℚ) * (C.wireValRat v hn.le w₁ + C.wireValRat v hn.le w₂) = _
      rw [mul_add, hz₁, hz₂, Int.cast_add]
    | sub w₁ w₂ =>
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hpair w₁ w₂
        (dvd_trans (by simp [gateDenProd, hg]) hgD) (dvd_trans (by simp [gateDenProd, hg]) hgD)
      refine ⟨z₁ - z₂, ?_⟩
      let d := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      simp only [Gate.evalValRat_sub, Gate.mulDepthVal_sub]
      change ((D ^ 2 ^ d : ℕ) : ℚ) * (C.wireValRat v hn.le w₁ - C.wireValRat v hn.le w₂) = _
      rw [mul_sub, hz₁, hz₂, Int.cast_sub]
    | max w₁ w₂ =>
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hpair w₁ w₂
        (dvd_trans (by simp [gateDenProd, hg]) hgD) (dvd_trans (by simp [gateDenProd, hg]) hgD)
      change ∃ z : ℤ, ((D ^ 2 ^ _ : ℕ) : ℚ) *
        Max.max (C.wireValRat v hn.le w₁) (C.wireValRat v hn.le w₂) = (z : ℚ)
      rcases le_total (C.wireValRat v hn.le w₁) (C.wireValRat v hn.le w₂) with h | h
      · exact ⟨z₂, by rw [max_eq_right h]; exact hz₂⟩
      · exact ⟨z₁, by rw [max_eq_left h]; exact hz₁⟩
    | min w₁ w₂ =>
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hpair w₁ w₂
        (dvd_trans (by simp [gateDenProd, hg]) hgD) (dvd_trans (by simp [gateDenProd, hg]) hgD)
      change ∃ z : ℤ, ((D ^ 2 ^ _ : ℕ) : ℚ) *
        Min.min (C.wireValRat v hn.le w₁) (C.wireValRat v hn.le w₂) = (z : ℚ)
      rcases le_total (C.wireValRat v hn.le w₁) (C.wireValRat v hn.le w₂) with h | h
      · exact ⟨z₁, by rw [min_eq_left h]; exact hz₁⟩
      · exact ⟨z₂, by rw [min_eq_right h]; exact hz₂⟩
    | gt w₁ w₂ =>
      let d := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      change ∃ z : ℤ, ((D ^ 2 ^ d : ℕ) : ℚ) *
        (if C.wireValRat v hn.le w₁ > C.wireValRat v hn.le w₂ then 1 else 0) = (z : ℚ)
      split_ifs
      · exact ⟨((D ^ 2 ^ d : ℕ) : ℤ), by simp⟩
      · exact ⟨0, by simp⟩
    | constMul c w =>
      let D₀ := prefixDenProd C v m * wireDenProd v w
      have hD_cm : D = D₀ * c.den := by
        have : gateDenProd v (C.gates ⟨m, hn⟩) = c.den * wireDenProd v w := by
          simp [gateDenProd, hg]
        rw [hD_eq, this]; dsimp [D₀]; ring
      let d := C.wireMulDepth hn.le w
      obtain ⟨zw, hzw⟩ := hwire_int w d D₀ (dvd_mul_left _ _) (dvd_mul_right _ _) le_rfl
      have hdvd : D₀ ^ 2 ^ d * c.den ∣ D ^ 2 ^ d := by
        rw [hD_cm]; nth_rw 2 [mul_pow]
        exact Nat.mul_dvd_mul_left (D₀ ^ 2 ^ d)
          (dvd_pow_self c.den (Nat.ne_of_gt (Nat.one_le_two_pow (n := d))))
      refine exists_int_mul_of_dvd hdvd ⟨c.num * zw, ?_⟩
      change ((D₀ ^ 2 ^ d * c.den : ℕ) : ℚ) * (c * C.wireValRat v hn.le w) = _
      rw [Nat.cast_mul, Int.cast_mul]
      calc (((D₀ ^ 2 ^ d : ℕ) : ℚ) * (c.den : ℚ)) * (c * C.wireValRat v hn.le w)
          = ((c.den : ℚ) * c) * (((D₀ ^ 2 ^ d : ℕ) : ℚ) * C.wireValRat v hn.le w) := by ring
        _ = (c.num : ℚ) * (zw : ℚ) := by rw [rat_den_mul_self, hzw]
    | mul w₁ w₂ =>
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hpair w₁ w₂
        (dvd_trans (by simp [gateDenProd, hg]) hgD) (dvd_trans (by simp [gateDenProd, hg]) hgD)
      let d₀ := Max.max (C.wireMulDepth hn.le w₁) (C.wireMulDepth hn.le w₂)
      refine ⟨z₁ * z₂, ?_⟩
      change ((D ^ 2 ^ (d₀ + 1) : ℕ) : ℚ) *
        (C.wireValRat v hn.le w₁ * C.wireValRat v hn.le w₂) = _
      rw [show D ^ 2 ^ (d₀ + 1) = D ^ 2 ^ d₀ * D ^ 2 ^ d₀ by rw [pow_succ, mul_two, pow_add],
        Nat.cast_mul, Int.cast_mul]
      calc (((D ^ 2 ^ d₀ : ℕ) : ℚ) * ((D ^ 2 ^ d₀ : ℕ) : ℚ)) *
            (C.wireValRat v hn.le w₁ * C.wireValRat v hn.le w₂)
          = (((D ^ 2 ^ d₀ : ℕ) : ℚ) * C.wireValRat v hn.le w₁) *
              (((D ^ 2 ^ d₀ : ℕ) : ℚ) * C.wireValRat v hn.le w₂) := by ring
        _ = (z₁ : ℚ) * (z₂ : ℚ) := by rw [hz₁, hz₂]

private lemma den_le_of_mul_eq_int {Δ : ℕ} (hΔ : 0 < Δ) {q : ℚ} {z : ℤ}
    (h : (Δ : ℚ) * q = (z : ℚ)) : q.den ≤ Δ := by
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have h1 : (((Δ : ℤ) * q.num : ℤ) : ℚ) = ((z * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (Δ : ℚ) * (q.num : ℚ) = (Δ : ℚ) * (q * (q.den : ℚ)) := by
          nth_rw 2 [← q.num_div_den]; rw [div_mul_cancel₀ _ hqden]
      _ = ((Δ : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h]
  have hdvd_int : (q.den : ℤ) ∣ (Δ : ℤ) * q.num :=
    ⟨z, by rw [mul_comm (q.den : ℤ) z]; exact Rat.intCast_inj.mp h1⟩
  have hdvd_nat : q.den ∣ Δ * q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_int; simpa [Int.natAbs_mul] using this
  exact Nat.le_of_dvd hΔ (q.reduced.symm.dvd_of_dvd_mul_right hdvd_nat)

/-- Numerator and denominator growth bound for rational evaluation under multiplicative depth. -/
theorem rat_num_den_bound (C : Circuit α) (v : α → ℚ) {M : ℕ} (hM : 2 ≤ M)
    (hC : C.HasConstBound M) (hv : ∀ x, (v x).num.natAbs ≤ M ∧ (v x).den ≤ M) :
    (C.evalRat v).num.natAbs ≤ M ^ ((3 * C.size + 2) * 2 ^ C.mulDepth) ∧
      (C.evalRat v).den ≤ M ^ ((2 * C.size + 1) * 2 ^ C.mulDepth) := by
  have hM1 : 1 ≤ M := le_trans (by decide) hM
  let P := prefixDenProd C v C.size * wireDenProd v C.output
  have hP_pos : 0 < P := Nat.mul_pos (one_le_prefixDenProd C v C.size) (one_le_wireDenProd v _)
  have hP_le : P ≤ M ^ (2 * C.size + 1) := by
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul (prefixDenProd_le C v hM1 hC.1 (fun x ↦ (hv x).2) C.size)
      (wireDenProd_le v C.output hM1 hC.2 (fun x ↦ (hv x).2))
  have hΔ_int : ∃ z : ℤ, ((P ^ 2 ^ C.mulDepth : ℕ) : ℚ) * C.evalRat v = (z : ℚ) := by
    rw [Circuit.evalRat, Circuit.mulDepth]
    cases ho : C.output with
    | const q =>
      have hqd : q.den ∣ P := by dsimp [P]; rw [ho]; exact dvd_mul_left _ _
      have hdvd : q.den ∣ P ^ 2 ^ C.wireMulDepth le_rfl (.const q) :=
        dvd_trans hqd (dvd_pow_self P (Nat.ne_of_gt (Nat.one_le_two_pow (n := _))))
      exact exists_int_mul_of_dvd hdvd ⟨q.num, by simp [rat_den_mul_self q]⟩
    | input x =>
      have hxd : (v x).den ∣ P := by dsimp [P]; rw [ho]; exact dvd_mul_left _ _
      have hdvd : (v x).den ∣ P ^ 2 ^ C.wireMulDepth le_rfl (.input x) :=
        dvd_trans hxd (dvd_pow_self P (Nat.ne_of_gt (Nat.one_le_two_pow (n := _))))
      exact exists_int_mul_of_dvd hdvd ⟨(v x).num, by simp [rat_den_mul_self (v x)]⟩
    | gate j =>
      have hj := exists_int_mul_gate C v j
      have hdvd := pow_dvd_pow_of_dvd_le (b := P) (n := 2 ^ C.gateMulDepth j)
        (dvd_trans (prefixDenProd_dvd_of_le C v j.isLt) (dvd_mul_right _ _)) le_rfl
      simpa [Circuit.wireValRat_gate, Circuit.wireMulDepth_gate] using exists_int_mul_of_dvd hdvd hj
  obtain ⟨z, hz⟩ := hΔ_int
  have hden_le : (C.evalRat v).den ≤ M ^ ((2 * C.size + 1) * 2 ^ C.mulDepth) :=
    le_trans (den_le_of_mul_eq_int (Nat.pow_pos hP_pos) hz)
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hP_le _)
  have h_abs_size : |C.evalRat v| ≤ (M : ℚ) ^ ((C.size + 1) * 2 ^ C.mulDepth) :=
    le_trans (evalRat_abs_le C v hM hC (fun x ↦ rat_abs_le_natAbs (hv x).1))
      (pow_le_pow_right₀ (by exact_mod_cast hM1)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right C.depth_le_size 1)))
  have hnum_rat : ((C.evalRat v).num.natAbs : ℚ) = |C.evalRat v| * ((C.evalRat v).den : ℚ) := by
    have hden_abs : |((C.evalRat v).den : ℚ)| = ((C.evalRat v).den : ℚ) :=
      abs_of_pos (Nat.cast_pos.mpr (C.evalRat v).den_pos)
    have hq0 : ((C.evalRat v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C.evalRat v).den_ne_zero
    nth_rw 2 [← (C.evalRat v).num_div_den]
    rw [abs_div, hden_abs, div_mul_cancel₀ _ hq0, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have hnum_le_rat : ((C.evalRat v).num.natAbs : ℚ) ≤
      (M : ℚ) ^ ((3 * C.size + 2) * 2 ^ C.mulDepth) := by
    rw [hnum_rat]
    have hden_q : ((C.evalRat v).den : ℚ) ≤ (M : ℚ) ^ ((2 * C.size + 1) * 2 ^ C.mulDepth) := by
      exact_mod_cast hden_le
    calc |C.evalRat v| * ((C.evalRat v).den : ℚ)
        ≤ (M : ℚ) ^ ((C.size + 1) * 2 ^ C.mulDepth) *
            (M : ℚ) ^ ((2 * C.size + 1) * 2 ^ C.mulDepth) :=
          mul_le_mul h_abs_size hden_q (by positivity) (by positivity)
      _ = (M : ℚ) ^ ((3 * C.size + 2) * 2 ^ C.mulDepth) := by
          rw [← pow_add, show (C.size + 1) * 2 ^ C.mulDepth + (2 * C.size + 1) * 2 ^ C.mulDepth =
            (3 * C.size + 2) * 2 ^ C.mulDepth by ring]
  exact ⟨by exact_mod_cast hnum_le_rat, hden_le⟩

/-- Bit-length numerator/denominator bound for $B$-well-behaved circuits on $B_0$-bit rational
inputs and constants ($B_0 \ge 1$). -/
theorem rat_num_den_bound_of_isWellBehaved {B B₀ : ℕ} (C : Circuit α) (v : α → ℚ)
    (hB₀ : 1 ≤ B₀) (hwb : IsWellBehaved B C) (hC : C.HasConstBound (2 ^ B₀))
    (hv : ∀ x, (v x).num.natAbs ≤ 2 ^ B₀ ∧ (v x).den ≤ 2 ^ B₀) :
    (C.evalRat v).num.natAbs ≤ 2 ^ (B₀ * (3 * C.size + 2) * (B * (C.size + 2))) ∧
      (C.evalRat v).den ≤ 2 ^ (B₀ * (2 * C.size + 1) * (B * (C.size + 2))) := by
  have hM : 2 ≤ 2 ^ B₀ := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hB₀)
  obtain ⟨hn, hd⟩ := rat_num_den_bound C v hM hC hv
  rw [isWellBehaved_iff] at hwb; rw [← pow_mul] at hn hd
  refine ⟨le_trans hn (Nat.pow_le_pow_right (by decide) ?_),
    le_trans hd (Nat.pow_le_pow_right (by decide) ?_)⟩
  · calc B₀ * ((3 * C.size + 2) * 2 ^ C.mulDepth)
        = (B₀ * (3 * C.size + 2)) * 2 ^ C.mulDepth := by ring
      _ ≤ (B₀ * (3 * C.size + 2)) * (B * (C.size + 2)) := Nat.mul_le_mul_left _ hwb
      _ = B₀ * (3 * C.size + 2) * (B * (C.size + 2)) := by ring
  · calc B₀ * ((2 * C.size + 1) * 2 ^ C.mulDepth)
        = (B₀ * (2 * C.size + 1)) * 2 ^ C.mulDepth := by ring
      _ ≤ (B₀ * (2 * C.size + 1)) * (B * (C.size + 2)) := Nat.mul_le_mul_left _ hwb
      _ = B₀ * (2 * C.size + 1) * (B * (C.size + 2)) := by ring

end GrowthBounds

end PaperLib.ArithCircuit
