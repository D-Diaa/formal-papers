module

public import PaperLib.Combinatorics.BooleanFunction.NestedCanalizing
public import PaperLib.Computability.Circuit.Formula
public import PaperLib.Computability.Circuit.UnboundedFanIn
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Unbounded-Fan-In Threshold Circuits, Lookup-Table Synthesis, and `TC0` Closure

This module develops unbounded-fan-in straight-line Boolean threshold circuits
(`BooleanCircuit.ThresholdCircuit`) over `BooleanCircuit.Wire`, complexity class
`Computability.InTC0`, formula characterization of `BooleanCircuit.InNC1`, the open separation
conjecture `Computability.TC0EqNC1`, logarithmic-width lookup-table synthesis, and uniform
constant-depth composition closure under standard Lean axioms.

## Main declarations

- `BooleanCircuit.ThresholdGate`, `BooleanCircuit.ThresholdCircuit`,
  `BooleanCircuit.ThresholdCircuit.eval`, `BooleanCircuit.ThresholdCircuit.Computes`,
  `BooleanCircuit.ThresholdCircuit.depth`, `BooleanCircuit.ThresholdCircuit.wireCount`,
  `BooleanCircuit.ThresholdCircuit.totalSize`: threshold gates (`compl`, `atLeast`, derived
  `conj`, `disj`, `maj`) and straight-line threshold circuits with depth and wire-size bounds.
- `BooleanCircuit.ThresholdCircuit.const`, `BooleanCircuit.ThresholdCircuit.compl`,
  `BooleanCircuit.ThresholdCircuit.mapInput`, `BooleanCircuit.ThresholdCircuit.pack`,
  `BooleanCircuit.ThresholdCircuit.substWires`, `BooleanCircuit.ThresholdCircuit.composeFin`,
  `BooleanCircuit.Circuit.toThresholdCircuit`, `BooleanCircuit.Formula.toThresholdCircuit`:
  combinators and embeddings from `Circuit` and `Formula`.
- `BooleanCircuit.lookupTableCircuit`, `BooleanCircuit.exists_poly_totalSize_lookupTableCircuit`:
  depth-3 DNF lookup-table synthesis and uniform polynomial total-size bounds for logarithmic
  widths.
- `Computability.InTC0`, `Computability.TC0EqNC1`, `Computability.TC0NeNC1`,
  `Computability.inNC1_of_depth_le_clog`, `Computability.inNC1_iff_formula`,
  `Computability.InTC0.compl`, `Computability.InTC0.compose_fin`,
  `Computability.inTC0_lookupTable_comp`, `Computability.inTC0_andBool`,
  `Computability.not_computes_andBool_two_of_depth_eq_zero`: `TC0` class, `NC1` formula
  characterization, the $\mathrm{TC}^0 = \mathrm{NC}^1$ question, constant-depth closure, and
  `PaperLib.BooleanFunction.andBool` witnesses.
-/

public section

namespace BooleanCircuit

private lemma foldr_max_le_iff {ns : List ℕ} {d : ℕ} :
    ns.foldr max 0 ≤ d ↔ ∀ n ∈ ns, n ≤ d := by
  induction ns with | nil => simp | cons _ _ ih => simp [ih, max_le_iff]

private lemma foldr_max_replicate_zero (n : ℕ) : (List.replicate n 0).foldr max 0 = 0 := by
  induction n with | zero => rfl | succ _ ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl

/-! ### Unbounded-Fan-In Threshold Gates -/

/-- Unbounded-fan-in threshold gate at stage $k \in \mathbb{N}$ over input variables $\alpha$. -/
inductive ThresholdGate (α : Type*) (k : ℕ) : Type _ where
  /-- Unary Boolean complement gate $\neg w$. -/
  | compl (w : Wire α k) : ThresholdGate α k
  /-- Unbounded-fan-in threshold gate testing $\theta \le \sum_{w \in ws} w$. -/
  | atLeast (θ : ℕ) (ws : List (Wire α k)) : ThresholdGate α k
  deriving DecidableEq

namespace ThresholdGate

variable {α β : Type*} {k m : ℕ}

/-- `ThresholdGate α k` is nontrivial via distinct complement constants. -/
instance instNontrivial : Nontrivial (ThresholdGate α k) :=
  ⟨⟨.compl (.const false), .compl (.const true),
    fun h ↦ Bool.false_ne_true (Wire.const.inj (ThresholdGate.compl.inj h))⟩⟩

/-- Input wire list of a threshold gate. -/
def wires : ThresholdGate α k → List (Wire α k) | .compl w => [w] | .atLeast _ ws => ws

/-- Definitional unfolding of `ThresholdGate.wires`. -/
lemma wires_def (g : ThresholdGate α k) :
    g.wires = match g with | .compl w => [w] | .atLeast _ ws => ws := by cases g <;> rfl

/-- Input fan-in (arity) of a threshold gate. -/
def arity : ThresholdGate α k → ℕ | .compl _ => 1 | .atLeast _ ws => ws.length

/-- Definitional unfolding of `ThresholdGate.arity`. -/
lemma arity_def (g : ThresholdGate α k) :
    g.arity = match g with | .compl _ => 1 | .atLeast _ ws => ws.length := by cases g <;> rfl

/-- Complement gates have arity $1$. -/
@[simp, grind =] lemma arity_compl (w : Wire α k) : (ThresholdGate.compl w).arity = 1 := by rfl

/-- Threshold gates have arity `ws.length`. -/
@[simp, grind =] lemma arity_atLeast (θ : ℕ) (ws : List (Wire α k)) :
    (ThresholdGate.atLeast θ ws).arity = ws.length := by rfl

/-- Unbounded-fan-in conjunction gate $\bigwedge_{w \in ws} w$ encoded with threshold
`ws.length`. -/
def conj (ws : List (Wire α k)) : ThresholdGate α k := .atLeast ws.length ws

/-- Definitional unfolding of `ThresholdGate.conj`. -/
lemma conj_def (ws : List (Wire α k)) :
    (conj ws : ThresholdGate α k) = .atLeast ws.length ws := by rfl

/-- Conjunction gates have arity `ws.length`. -/
@[simp, grind =] lemma arity_conj (ws : List (Wire α k)) : (conj ws).arity = ws.length := by rfl

/-- Unbounded-fan-in disjunction gate $\bigvee_{w \in ws} w$ encoded as threshold $1$. -/
def disj (ws : List (Wire α k)) : ThresholdGate α k := .atLeast 1 ws

/-- Definitional unfolding of `ThresholdGate.disj`. -/
lemma disj_def (ws : List (Wire α k)) : (disj ws : ThresholdGate α k) = .atLeast 1 ws := by rfl

/-- Disjunction gates have arity `ws.length`. -/
@[simp, grind =] lemma arity_disj (ws : List (Wire α k)) : (disj ws).arity = ws.length := by rfl

/-- Strict majority gate over `ws`, testing `ws.length / 2 + 1 ≤ count`. -/
def maj (ws : List (Wire α k)) : ThresholdGate α k := .atLeast (ws.length / 2 + 1) ws

/-- Definitional unfolding of `ThresholdGate.maj`. -/
lemma maj_def (ws : List (Wire α k)) :
    (maj ws : ThresholdGate α k) = .atLeast (ws.length / 2 + 1) ws := by rfl

/-- Majority gates have arity `ws.length`. -/
@[simp, grind =] lemma arity_maj (ws : List (Wire α k)) : (maj ws).arity = ws.length := by rfl

/-- Embeds a stage-$k$ threshold gate into stage $m$ when $k \le m$. -/
def castLE (h : k ≤ m) : ThresholdGate α k → ThresholdGate α m
  | .compl w => .compl (w.castLE h) | .atLeast θ ws => .atLeast θ (ws.map (Wire.castLE h))

/-- Definitional unfolding of `ThresholdGate.castLE`. -/
lemma castLE_def (h : k ≤ m) (g : ThresholdGate α k) : g.castLE h = match g with
    | .compl w => .compl (w.castLE h)
    | .atLeast θ ws => .atLeast θ (ws.map (Wire.castLE h)) := by cases g <;> rfl

/-- `ThresholdGate.castLE` along `le_rfl` is the identity. -/
@[simp, grind =] lemma castLE_rfl (g : ThresholdGate α k) : g.castLE le_rfl = g := by
  have hid : (Wire.castLE le_rfl : Wire α k → Wire α k) = id := funext Wire.castLE_rfl
  cases g <;> simp [castLE_def, hid]

/-- Relabels input variables along $f : \alpha \to \beta$ in a threshold gate. -/
def mapInput (f : α → β) : ThresholdGate α k → ThresholdGate β k
  | .compl w => .compl (w.mapInput f) | .atLeast θ ws => .atLeast θ (ws.map (Wire.mapInput f))

/-- Definitional unfolding of `ThresholdGate.mapInput`. -/
lemma mapInput_def (f : α → β) (g : ThresholdGate α k) : g.mapInput f = match g with
    | .compl w => .compl (w.mapInput f)
    | .atLeast θ ws => .atLeast θ (ws.map (Wire.mapInput f)) := by cases g <;> rfl

/-- `ThresholdGate.mapInput` along `id` is the identity. -/
@[simp, grind =] lemma mapInput_id (g : ThresholdGate α k) : g.mapInput id = g := by
  have hid : (Wire.mapInput id : Wire α k → Wire α k) = id := funext Wire.mapInput_id
  cases g <;> simp [mapInput_def, hid]

/-- Evaluates a stage-$k$ threshold gate on `Bool`. -/
def evalVal (v : α → Bool) (prev : Fin k → Bool) : ThresholdGate α k → Bool
  | .compl w => !(w.evalVal v prev)
  | .atLeast θ ws => decide (θ ≤ ws.countP (fun w ↦ w.evalVal v prev))

/-- Definitional unfolding of `ThresholdGate.evalVal`. -/
lemma evalVal_def (v : α → Bool) (prev : Fin k → Bool) (g : ThresholdGate α k) :
    g.evalVal v prev = match g with
    | .compl w => !(w.evalVal v prev)
    | .atLeast θ ws => decide (θ ≤ ws.countP (fun w ↦ w.evalVal v prev)) := by cases g <;> rfl

/-- Evaluating `compl` negates the operand wire value. -/
@[simp, grind =] lemma evalVal_compl (v : α → Bool) (prev : Fin k → Bool) (w : Wire α k) :
    (ThresholdGate.compl w).evalVal v prev = !(w.evalVal v prev) := by rfl

/-- Evaluating `atLeast θ ws` tests whether at least $\theta$ wires evaluate to `true`. -/
@[simp, grind =] lemma evalVal_atLeast (v : α → Bool) (prev : Fin k → Bool) (θ : ℕ)
    (ws : List (Wire α k)) : (ThresholdGate.atLeast θ ws).evalVal v prev =
      decide (θ ≤ ws.countP (fun w ↦ w.evalVal v prev)) := by rfl

/-- Evaluating `conj` takes the Boolean conjunction across `ws`. -/
@[simp, grind =] lemma evalVal_conj (v : α → Bool) (prev : Fin k → Bool) (ws : List (Wire α k)) :
    (conj ws).evalVal v prev = ws.all (fun w ↦ w.evalVal v prev) := by
  rw [conj_def, evalVal_atLeast]; exact Bool.eq_iff_iff.mpr
    ⟨fun h ↦ List.all_eq_true.mpr (List.countP_eq_length.mp
       (Nat.le_antisymm List.countP_le_length (decide_eq_true_eq.mp h))),
     fun h ↦ decide_eq_true_eq.mpr (List.countP_eq_length.mpr (List.all_eq_true.mp h)).ge⟩

/-- Evaluating `disj` takes the Boolean disjunction across `ws`. -/
@[simp, grind =] lemma evalVal_disj (v : α → Bool) (prev : Fin k → Bool) (ws : List (Wire α k)) :
    (disj ws).evalVal v prev = ws.any (fun w ↦ w.evalVal v prev) := by
  rw [disj_def, evalVal_atLeast]; exact Bool.eq_iff_iff.mpr
    ⟨fun h ↦ List.any_eq_true.mpr (List.countP_pos_iff.mp (decide_eq_true_eq.mp h)),
     fun h ↦ decide_eq_true_eq.mpr (List.countP_pos_iff.mpr (List.any_eq_true.mp h))⟩

/-- Evaluating `maj ws` tests strict majority `ws.length / 2 + 1 ≤ count`. -/
@[simp, grind =] lemma evalVal_maj (v : α → Bool) (prev : Fin k → Bool) (ws : List (Wire α k)) :
    (maj ws).evalVal v prev =
      decide (ws.length / 2 + 1 ≤ ws.countP (fun w ↦ w.evalVal v prev)) := by rfl

/-- Evaluating a stage-cast gate pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma evalVal_castLE (h : k ≤ m) (v : α → Bool) (prev : Fin m → Bool)
    (g : ThresholdGate α k) :
    (g.castLE h).evalVal v prev = g.evalVal v (fun j ↦ prev (j.castLE h)) := by
  cases g <;> simp [castLE_def, List.countP_map, Function.comp_def]

/-- Evaluating a relabeled gate at $v$ equals evaluating at $v \circ f$. -/
@[simp, grind =] lemma evalVal_mapInput (f : α → β) (v : β → Bool) (prev : Fin k → Bool)
    (g : ThresholdGate α k) : (g.mapInput f).evalVal v prev = g.evalVal (v ∘ f) prev := by
  cases g <;> simp [mapInput_def, List.countP_map, Function.comp_def]

/-- Combinational depth of a stage-$k$ threshold gate given prior gate depths
`prev : Fin k → ℕ`. -/
def depthVal (prev : Fin k → ℕ) : ThresholdGate α k → ℕ
  | .compl w => w.depthVal prev + 1
  | .atLeast _ ws => (ws.map (Wire.depthVal prev)).foldr max 0 + 1

/-- Definitional unfolding of `ThresholdGate.depthVal`. -/
lemma depthVal_def (prev : Fin k → ℕ) (g : ThresholdGate α k) : g.depthVal prev = match g with
    | .compl w => w.depthVal prev + 1
    | .atLeast _ ws => (ws.map (Wire.depthVal prev)).foldr max 0 + 1 := by cases g <;> rfl

/-- Depth of `compl` is one plus its operand wire depth. -/
@[simp, grind =] lemma depthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (ThresholdGate.compl w).depthVal prev = w.depthVal prev + 1 := by rfl

/-- Depth of `atLeast` is one plus the maximum wire depth. -/
@[simp, grind =] lemma depthVal_atLeast (prev : Fin k → ℕ) (θ : ℕ) (ws : List (Wire α k)) :
    (ThresholdGate.atLeast θ ws).depthVal prev =
      (ws.map (Wire.depthVal prev)).foldr max 0 + 1 := by rfl

/-- Depth of `conj` is one plus the maximum wire depth. -/
@[simp, grind =] lemma depthVal_conj (prev : Fin k → ℕ) (ws : List (Wire α k)) :
    (conj ws).depthVal prev = (ws.map (Wire.depthVal prev)).foldr max 0 + 1 := by rfl

/-- Depth of `disj` is one plus the maximum wire depth. -/
@[simp, grind =] lemma depthVal_disj (prev : Fin k → ℕ) (ws : List (Wire α k)) :
    (disj ws).depthVal prev = (ws.map (Wire.depthVal prev)).foldr max 0 + 1 := by rfl

/-- Uniform expression for `ThresholdGate.depthVal` via `ThresholdGate.wires`. -/
lemma depthVal_eq_foldr (prev : Fin k → ℕ) (g : ThresholdGate α k) :
    g.depthVal prev = (g.wires.map (Wire.depthVal prev)).foldr max 0 + 1 := by
  cases g <;> simp [wires_def]

/-- Every threshold gate contributes at least $1$ to combinational depth. -/
lemma one_le_depthVal (prev : Fin k → ℕ) (g : ThresholdGate α k) : 1 ≤ g.depthVal prev := by
  cases g <;> simp

/-- Relabeling input variables leaves `ThresholdGate.depthVal` unchanged. -/
@[simp, grind =] lemma depthVal_mapInput (f : α → β) (prev : Fin k → ℕ) (g : ThresholdGate α k) :
    (g.mapInput f).depthVal prev = g.depthVal prev := by
  cases g <;> simp [mapInput_def, Function.comp_def]

end ThresholdGate

/-! ### Straight-Line Threshold Circuits -/

/-- A straight-line unbounded-fan-in threshold circuit over input variable type $\alpha$. -/
@[ext] structure ThresholdCircuit (α : Type*) where
  /-- Total number of internal gates in the threshold circuit. -/
  size : ℕ
  /-- Dependent sequence of internal threshold gates at each stage $k$. -/
  gates : (k : Fin size) → ThresholdGate α k.val
  /-- Terminal output wire drawn from constants, inputs, or any internal gate. -/
  output : Wire α size

namespace ThresholdCircuit

section EvalAndMeasures

variable {α : Type*}

/-- `ThresholdCircuit α` is nontrivial over any input type $\alpha$. -/
instance instNontrivial : Nontrivial (ThresholdCircuit α) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, ⟨1, fun _ ↦ .compl (.const false), .const false⟩,
    fun h ↦ Nat.zero_ne_one (congrArg size h)⟩⟩

/-- Boolean value computed at internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$. -/
def gateVal (C : ThresholdCircuit α) (v : α → Bool) (k : Fin C.size) : Bool :=
  (C.gates k).evalVal v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `ThresholdCircuit.gateVal`. -/
lemma gateVal_eq (C : ThresholdCircuit α) (v : α → Bool) (k : Fin C.size) :
    C.gateVal v k = (C.gates k).evalVal v
      (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateVal]

/-- Prefix-agreement invariance for `ThresholdCircuit.gateVal`. -/
lemma gateVal_congr_prefix {C₁ C₂ : ThresholdCircuit α} {m : ℕ} (hm₁ : m ≤ C₁.size)
    (hm₂ : m ≤ C₂.size) (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (v : α → Bool) (k : ℕ) (hk : k < m) :
    C₁.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with | ind n ih =>
    rw [gateVal_eq, gateVal_eq, hg n hk]; congr 1; ext j
    exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Value carried by a stage-$k$ wire $w$ in threshold circuit $C$. -/
def wireVal (C : ThresholdCircuit α) (v : α → Bool) {k : ℕ} (hk : k ≤ C.size)
    (w : Wire α k) : Bool :=
  w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional unfolding of `ThresholdCircuit.wireVal`. -/
lemma wireVal_def (C : ThresholdCircuit α) (v : α → Bool) {k : ℕ} (hk : k ≤ C.size)
    (w : Wire α k) : C.wireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by rfl

/-- Constant wire `.const b` evaluates to `b`. -/
@[simp, grind =] lemma wireVal_const_bool (C : ThresholdCircuit α) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (b : Bool) : C.wireVal v hk (.const b) = b := by cases b <;> rfl

/-- Input wire `.input x` evaluates to `v x`. -/
@[simp, grind =] lemma wireVal_input (C : ThresholdCircuit α) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (x : α) : C.wireVal v hk (.input x) = v x := by rfl

/-- Internal gate wire `.gate j` evaluates to `C.gateVal`. -/
@[simp, grind =] lemma wireVal_gate (C : ThresholdCircuit α) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (j : Fin k) :
    C.wireVal v hk (.gate j) = C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by rfl

/-- Stage inclusion `Wire.castLE` preserves threshold circuit wire evaluation. -/
@[simp, grind =] lemma wireVal_castLE (C : ThresholdCircuit α) (v : α → Bool) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ C.size) (w : Wire α k) :
    C.wireVal v hm (w.castLE hkm) = C.wireVal v (le_trans hkm hm) w := by simp [wireVal_def]

/-- Boolean output value computed by threshold circuit $C$ on $v$. -/
def eval (C : ThresholdCircuit α) (v : α → Bool) : Bool := C.wireVal v le_rfl C.output

/-- Definitional unfolding of `ThresholdCircuit.eval`. -/
lemma eval_def (C : ThresholdCircuit α) (v : α → Bool) :
    C.eval v = C.wireVal v le_rfl C.output := by rfl

/-- A threshold circuit $C$ computes $f$ if `C.eval v = f v` for all $v$. -/
def Computes (C : ThresholdCircuit α) (f : (α → Bool) → Bool) : Prop := ∀ v, C.eval v = f v

/-- Definitional unfolding of `ThresholdCircuit.Computes`. -/
lemma computes_def (C : ThresholdCircuit α) (f : (α → Bool) → Bool) :
    C.Computes f = ∀ v, C.eval v = f v := by rfl

/-- Equivalence unfolding `ThresholdCircuit.Computes`. -/
@[simp, grind =] lemma computes_iff {C : ThresholdCircuit α} {f : (α → Bool) → Bool} :
    C.Computes f ↔ ∀ v, C.eval v = f v := Iff.rfl

/-- Positive and negative non-vacuity witness for `ThresholdCircuit.Computes`. -/
lemma exists_computes_and_not_computes : ∃ (C₁ C₂ : ThresholdCircuit α),
    C₁.Computes (fun _ ↦ true) ∧ ¬ C₂.Computes (fun _ ↦ true) :=
  ⟨⟨0, fun k ↦ Fin.elim0 k, .const true⟩, ⟨0, fun k ↦ Fin.elim0 k, .const false⟩,
    fun _ ↦ by rfl, fun h ↦ Bool.false_ne_true (h fun _ ↦ false)⟩

/-- Combinational depth of internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$. -/
def gateDepth (C : ThresholdCircuit α) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `ThresholdCircuit.gateDepth`. -/
lemma gateDepth_eq (C : ThresholdCircuit α) (k : Fin C.size) :
    C.gateDepth k = (C.gates k).depthVal
      (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateDepth]

/-- Prefix-agreement invariance for `ThresholdCircuit.gateDepth`. -/
lemma gateDepth_congr_prefix {C₁ C₂ : ThresholdCircuit α} {m : ℕ} (hm₁ : m ≤ C₁.size)
    (hm₂ : m ≤ C₂.size) (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (k : ℕ) (hk : k < m) :
    C₁.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with | ind n ih =>
    rw [gateDepth_eq, gateDepth_eq, hg n hk]; congr 1; ext j
    exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Combinational depth of a stage-$k$ wire $w$ in $C$. -/
def wireDepth (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional unfolding of `ThresholdCircuit.wireDepth`. -/
lemma wireDepth_def (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireDepth hk w =
      w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by rfl

/-- Constant wires have combinational depth $0$. -/
@[simp, grind =] lemma wireDepth_const (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size)
    (b : Bool) : C.wireDepth hk (.const b) = 0 := by rfl

/-- Input wires have combinational depth $0$. -/
@[simp, grind =] lemma wireDepth_input (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size)
    (x : α) : C.wireDepth hk (.input x) = 0 := by rfl

/-- Internal gate wire `.gate j` has depth `C.gateDepth`. -/
@[simp, grind =] lemma wireDepth_gate (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size)
    (j : Fin k) :
    C.wireDepth hk (.gate j) = C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by rfl

/-- Stage inclusion `Wire.castLE` preserves wire depth. -/
@[simp, grind =] lemma wireDepth_castLE (C : ThresholdCircuit α) {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ C.size) (w : Wire α k) :
    C.wireDepth hm (w.castLE hkm) = C.wireDepth (le_trans hkm hm) w := by simp [wireDepth_def]

/-- Combinational depth of threshold circuit $C$. -/
def depth (C : ThresholdCircuit α) : ℕ := C.wireDepth le_rfl C.output

/-- Definitional unfolding of `ThresholdCircuit.depth`. -/
lemma depth_def (C : ThresholdCircuit α) : C.depth = C.wireDepth le_rfl C.output := by rfl

/-- Every internal gate has combinational depth at least $1$. -/
lemma one_le_gateDepth (C : ThresholdCircuit α) (k : Fin C.size) : 1 ≤ C.gateDepth k := by
  rw [gateDepth_eq]; exact ThresholdGate.one_le_depthVal _ _

/-- Gate $k$ in a topologically ordered threshold circuit has depth at most $k + 1$. -/
lemma gateDepth_le_val_add_one (C : ThresholdCircuit α) (k : Fin C.size) :
    C.gateDepth k ≤ k.val + 1 := by
  induction hn : k.val using Nat.strongRecOn generalizing k with | ind n ih =>
    subst hn
    have hw : ∀ w : Wire α k.val,
        w.depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) ≤
          k.val := fun w ↦ by
      cases w with
      | const _ | input _ => exact Nat.zero_le _
      | gate j => have := ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl; simp; omega
    rw [gateDepth_eq]; cases C.gates k with
    | compl w => exact Nat.add_le_add_right (hw w) 1
    | atLeast _ ws =>
      exact Nat.add_le_add_right (foldr_max_le_iff.mpr fun d hd ↦ by
        rcases List.mem_map.mp hd with ⟨w, _, rfl⟩; exact hw w) 1

/-- Any stage-$k$ wire has combinational depth at most $k$. -/
lemma wireDepth_le (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireDepth hk w ≤ k := by
  cases w with
  | const _ | input _ => simp
  | gate j =>
    rw [wireDepth_gate]
    exact le_trans (C.gateDepth_le_val_add_one ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) j.isLt

/-- Combinational depth of $C$ never exceeds `C.size`. -/
lemma depth_le_size (C : ThresholdCircuit α) : C.depth ≤ C.size := C.wireDepth_le le_rfl C.output

/-- Total input wire fan-in across all internal gates of $C$. -/
def wireCount (C : ThresholdCircuit α) : ℕ := ∑ k : Fin C.size, (C.gates k).arity

/-- Definitional unfolding of `ThresholdCircuit.wireCount`. -/
lemma wireCount_def (C : ThresholdCircuit α) :
    C.wireCount = ∑ k : Fin C.size, (C.gates k).arity := by rfl

/-- Every internal gate's arity is bounded above by `C.wireCount`. -/
lemma arity_le_wireCount (C : ThresholdCircuit α) (k : Fin C.size) :
    (C.gates k).arity ≤ C.wireCount :=
  Finset.single_le_sum (f := fun j : Fin C.size ↦ (C.gates j).arity)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)

/-- Total circuit complexity size `C.size + C.wireCount`. -/
def totalSize (C : ThresholdCircuit α) : ℕ := C.size + C.wireCount

/-- Definitional unfolding of `ThresholdCircuit.totalSize`. -/
lemma totalSize_def (C : ThresholdCircuit α) : C.totalSize = C.size + C.wireCount := by rfl

/-- Every internal gate's arity never exceeds `C.totalSize`. -/
lemma arity_le_totalSize (C : ThresholdCircuit α) (k : Fin C.size) :
    (C.gates k).arity ≤ C.totalSize := le_trans (C.arity_le_wireCount k) (Nat.le_add_left _ _)

/-- Combinational depth never exceeds `C.totalSize`. -/
lemma depth_le_totalSize (C : ThresholdCircuit α) : C.depth ≤ C.totalSize :=
  le_trans C.depth_le_size (Nat.le_add_right _ _)

end EvalAndMeasures

section Combinators

variable {α β : Type*}

/-- Constant threshold circuit of size $0$ and depth $0$ outputting $b$. -/
def const (b : Bool) : ThresholdCircuit α := ⟨0, fun k ↦ Fin.elim0 k, .const b⟩

/-- `ThresholdCircuit.const b` has gate size $0$. -/
@[simp, grind =] lemma size_const (b : Bool) :
    (ThresholdCircuit.const b : ThresholdCircuit α).size = 0 := by rfl

/-- `ThresholdCircuit.const b` has total size $0$. -/
@[simp, grind =] lemma totalSize_const (b : Bool) :
    (ThresholdCircuit.const b : ThresholdCircuit α).totalSize = 0 := by
  simp [totalSize_def, wireCount_def]

/-- `ThresholdCircuit.const b` has depth $0$. -/
@[simp, grind =] lemma depth_const (b : Bool) :
    (ThresholdCircuit.const b : ThresholdCircuit α).depth = 0 := by rfl

/-- `ThresholdCircuit.const b` evaluates to `b`. -/
@[simp, grind =] lemma eval_const (b : Bool) (v : α → Bool) :
    (ThresholdCircuit.const b : ThresholdCircuit α).eval v = b := by cases b <;> rfl

/-- Unary complement combinator appending one `ThresholdGate.compl` gate negating `C.output`. -/
def compl (C : ThresholdCircuit α) : ThresholdCircuit α where
  size := C.size + 1
  gates k := if hk : k.val < C.size then C.gates ⟨k.val, hk⟩
    else .compl (C.output.castLE (Nat.not_lt.mp hk))
  output := .gate (Fin.last C.size)

/-- `C.compl` has gate size `C.size + 1`. -/
@[simp, grind =] lemma size_compl (C : ThresholdCircuit α) : C.compl.size = C.size + 1 := by rfl

private lemma gates_compl_lt (C : ThresholdCircuit α) (k : Fin C.compl.size)
    (hk : k.val < C.size) :
    C.compl.gates k = C.gates ⟨k.val, hk⟩ := by
  simp only [ThresholdCircuit.compl, hk, ↓reduceDIte]

private lemma gates_compl_ge (C : ThresholdCircuit α) (k : Fin C.compl.size)
    (hk : C.size ≤ k.val) :
    C.compl.gates k = .compl (C.output.castLE hk) := by
  simp only [ThresholdCircuit.compl, show ¬ k.val < C.size by omega, ↓reduceDIte]

/-- `C.compl` has total size `C.totalSize + 2`. -/
@[simp, grind =] lemma totalSize_compl (C : ThresholdCircuit α) :
    C.compl.totalSize = C.totalSize + 2 := by
  simp only [totalSize_def, size_compl, wireCount_def]
  change C.size + 1 + (∑ k : Fin (C.size + 1), (C.compl.gates k).arity) = _
  rw [Fin.sum_univ_castSucc]
  have hpref : (∑ k : Fin C.size, (C.compl.gates k.castSucc).arity) =
      ∑ k : Fin C.size, (C.gates k).arity :=
    Finset.sum_congr rfl fun k _ ↦ by rw [gates_compl_lt C k.castSucc k.isLt]; rfl
  rw [hpref, gates_compl_ge C (Fin.last C.size) le_rfl, ThresholdGate.arity_compl]; omega

/-- `C.compl` evaluates to `!(C.eval v)`. -/
@[simp, grind =] lemma eval_compl (C : ThresholdCircuit α) (v : α → Bool) :
    C.compl.eval v = !(C.eval v) := by
  change C.compl.gateVal v ⟨C.size, by rw [size_compl]; omega⟩ = _
  rw [gateVal_eq, C.gates_compl_ge _ le_rfl]
  simp only [Wire.castLE_rfl, ThresholdGate.evalVal_compl, eval_def, wireVal_def]
  congr 2; ext j; exact gateVal_congr_prefix (Nat.le_succ C.size) le_rfl
    (fun i hi ↦ C.gates_compl_lt ⟨i, by rw [size_compl]; omega⟩ hi) v j.val j.isLt

/-- `C.compl` increments combinational depth by $1$. -/
@[simp, grind =] lemma depth_compl (C : ThresholdCircuit α) : C.compl.depth = C.depth + 1 := by
  change C.compl.gateDepth ⟨C.size, by rw [size_compl]; omega⟩ = _
  rw [gateDepth_eq, C.gates_compl_ge _ le_rfl]
  simp only [Wire.castLE_rfl, ThresholdGate.depthVal_compl, depth_def, wireDepth_def]
  congr 2; ext j; exact gateDepth_congr_prefix (Nat.le_succ C.size) le_rfl
    (fun i hi ↦ C.gates_compl_lt ⟨i, by rw [size_compl]; omega⟩ hi) j.val j.isLt

/-- Relabels input variables along $f : \alpha \to \beta$ throughout a threshold circuit $C$. -/
def mapInput (f : α → β) (C : ThresholdCircuit α) : ThresholdCircuit β :=
  ⟨C.size, fun k ↦ (C.gates k).mapInput f, C.output.mapInput f⟩

/-- `ThresholdCircuit.mapInput` preserves gate size. -/
@[simp, grind =] lemma size_mapInput (f : α → β) (C : ThresholdCircuit α) :
    (C.mapInput f).size = C.size := by rfl

/-- `ThresholdCircuit.mapInput` preserves total size. -/
@[simp, grind =] lemma totalSize_mapInput (f : α → β) (C : ThresholdCircuit α) :
    (C.mapInput f).totalSize = C.totalSize := by
  simp only [totalSize_def, wireCount_def]
  change C.size + (∑ k : Fin C.size, ((C.gates k).mapInput f).arity) = _
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    cases C.gates k <;> simp [ThresholdGate.mapInput_def]

/-- `(C.mapInput f).eval v` equals `C.eval (v ∘ f)`. -/
@[simp, grind =] lemma eval_mapInput (f : α → β) (C : ThresholdCircuit α) (v : β → Bool) :
    (C.mapInput f).eval v = C.eval (v ∘ f) := by
  have hg : ∀ (k : ℕ) (hk : k < C.size), (C.mapInput f).gateVal v ⟨k, hk⟩ =
      C.gateVal (v ∘ f) ⟨k, hk⟩ := fun k hk ↦ by
    induction k using Nat.strongRecOn with | ind n ih =>
      rw [gateVal_eq, gateVal_eq]; dsimp only [mapInput]
      rw [ThresholdGate.evalVal_mapInput]; congr 1; ext j; exact ih j.val j.isLt _
  rw [eval_def, eval_def, wireVal_def, wireVal_def]; dsimp only [mapInput]
  rw [Wire.evalVal_mapInput]; congr 1; ext j; exact hg j.val j.isLt

/-- `ThresholdCircuit.mapInput` preserves combinational depth. -/
@[simp, grind =] lemma depth_mapInput (f : α → β) (C : ThresholdCircuit α) :
    (C.mapInput f).depth = C.depth := by
  have hg : ∀ (k : ℕ) (hk : k < C.size), (C.mapInput f).gateDepth ⟨k, hk⟩ =
      C.gateDepth ⟨k, hk⟩ := fun k hk ↦ by
    induction k using Nat.strongRecOn with | ind n ih =>
      rw [gateDepth_eq, gateDepth_eq]; dsimp only [mapInput]
      rw [ThresholdGate.depthVal_mapInput]; congr 1; ext j; exact ih j.val j.isLt _
  rw [depth_def, depth_def, wireDepth_def, wireDepth_def]; dsimp only [mapInput]
  rw [Wire.depthVal_mapInput]; congr 1; ext j; exact hg j.val j.isLt

private def substWire {Psize : ℕ} (subst : β → Wire α Psize) {k : ℕ} :
    Wire β k → Wire α (Psize + k)
  | .const b => .const b | .input b => (subst b).castLE (Nat.le_add_right Psize k)
  | .gate j => .gate ⟨Psize + j.val, by omega⟩

private def substGate {Psize : ℕ} (subst : β → Wire α Psize) {k : ℕ} :
    ThresholdGate β k → ThresholdGate α (Psize + k)
  | .compl w => .compl (substWire subst w)
  | .atLeast θ ws => .atLeast θ (ws.map (substWire subst))

private lemma evalVal_substWire (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    {k : ℕ} (v : α → Bool) (prev : Fin k → Bool) (Qprev : Fin (P.size + k) → Bool)
    (hP : ∀ i : Fin P.size, Qprev ⟨i.val, by omega⟩ = P.gateVal v i)
    (hC : ∀ j : Fin k, Qprev ⟨P.size + j.val, by omega⟩ = prev j) (w : Wire β k) :
    (substWire subst w).evalVal v Qprev =
      w.evalVal (fun b ↦ P.wireVal v le_rfl (subst b)) prev := by
  cases w with
  | const b => cases b <;> rfl
  | input b =>
    simp only [substWire, Wire.evalVal_castLE, Wire.evalVal_input, wireVal_def]
    congr 1; ext i; exact hP i
  | gate j => simp only [substWire, Wire.evalVal_gate]; exact hC j

private lemma evalVal_substGate (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    {k : ℕ} (v : α → Bool) (prev : Fin k → Bool) (Qprev : Fin (P.size + k) → Bool)
    (hP : ∀ i : Fin P.size, Qprev ⟨i.val, by omega⟩ = P.gateVal v i)
    (hC : ∀ j : Fin k, Qprev ⟨P.size + j.val, by omega⟩ = prev j) (g : ThresholdGate β k) :
    (substGate subst g).evalVal v Qprev =
      g.evalVal (fun b ↦ P.wireVal v le_rfl (subst b)) prev := by
  have hw := evalVal_substWire P subst v prev Qprev hP hC
  cases g <;> simp [substGate, List.countP_map, Function.comp_def, hw]

private lemma depthVal_substWire (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    {k D : ℕ} (hD : ∀ b, P.wireDepth le_rfl (subst b) ≤ D) (prev : Fin k → ℕ)
    (Qprev : Fin (P.size + k) → ℕ)
    (hP : ∀ i : Fin P.size, Qprev ⟨i.val, by omega⟩ = P.gateDepth i)
    (hC : ∀ j : Fin k, Qprev ⟨P.size + j.val, by omega⟩ ≤ prev j + D) (w : Wire β k) :
    (substWire subst w).depthVal Qprev ≤ w.depthVal prev + D := by
  cases w with
  | const _ => simp [substWire]
  | input b =>
    simp only [substWire, Wire.depthVal_castLE, Wire.depthVal_input, Nat.zero_add]
    have hw : (subst b).depthVal (fun j ↦ Qprev (j.castLE (Nat.le_add_right P.size k))) =
        P.wireDepth le_rfl (subst b) := by rw [wireDepth_def]; congr 1; ext i; exact hP i
    rw [hw]; exact hD b
  | gate j => simp only [substWire, Wire.depthVal_gate]; exact hC j

private lemma depthVal_substGate (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    {k D : ℕ} (hD : ∀ b, P.wireDepth le_rfl (subst b) ≤ D) (prev : Fin k → ℕ)
    (Qprev : Fin (P.size + k) → ℕ)
    (hP : ∀ i : Fin P.size, Qprev ⟨i.val, by omega⟩ = P.gateDepth i)
    (hC : ∀ j : Fin k, Qprev ⟨P.size + j.val, by omega⟩ ≤ prev j + D) (g : ThresholdGate β k) :
    (substGate subst g).depthVal Qprev ≤ g.depthVal prev + D := by
  have hw := depthVal_substWire P subst hD prev Qprev hP hC
  cases g with
  | compl w => simp only [substGate, ThresholdGate.depthVal_compl]; have := hw w; omega
  | atLeast _ ws =>
    simp only [substGate, ThresholdGate.depthVal_atLeast]
    have hl : ((ws.map (substWire subst)).map (Wire.depthVal Qprev)).foldr max 0 ≤
        (ws.map (Wire.depthVal prev)).foldr max 0 + D := foldr_max_le_iff.mpr fun d hd ↦ by
      rcases List.mem_map.mp hd with ⟨_, hw', rfl⟩; rcases List.mem_map.mp hw' with ⟨w, hm, rfl⟩
      exact le_trans (hw w)
        (Nat.add_le_add_right (foldr_max_le_iff.mp le_rfl _ (List.mem_map.mpr ⟨w, hm, rfl⟩)) D)
    omega

/-- Substitutes every input wire `.input b` of `C` with wire `subst b` inside `P`. -/
def substWires (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) : ThresholdCircuit α where
  size := P.size + C.size
  gates k := if hk : k.val < P.size then P.gates ⟨k.val, hk⟩
    else (substGate subst (C.gates ⟨k.val - P.size, by omega⟩)).castLE
      (Nat.add_sub_of_le (Nat.not_lt.mp hk)).le
  output := substWire subst C.output

/-- `substWires P subst C` has gate size `P.size + C.size`. -/
@[simp, grind =] lemma size_substWires (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) : (substWires P subst C).size = P.size + C.size := by rfl

private lemma gates_substWires_lt (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (i : Fin (substWires P subst C).size) (hi : i.val < P.size) :
    (substWires P subst C).gates i = P.gates ⟨i.val, hi⟩ := by
  simp only [substWires, hi, ↓reduceDIte]

private lemma gates_substWires_add (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (m : ℕ) (hm : m < C.size) :
    (substWires P subst C).gates ⟨P.size + m, by rw [size_substWires]; omega⟩ =
      substGate subst (C.gates ⟨m, hm⟩) := by
  simp only [substWires, show ¬ P.size + m < P.size by omega, ↓reduceDIte]
  generalize_proofs hp₁ hp₂; revert hp₁ hp₂; rw [Nat.add_sub_cancel_left]
  intro _ _; exact ThresholdGate.castLE_rfl _

/-- `substWires P subst C` has total size `P.totalSize + C.totalSize`. -/
@[simp, grind =] lemma totalSize_substWires (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) : (substWires P subst C).totalSize = P.totalSize + C.totalSize := by
  have har : ∀ {k} (g : ThresholdGate β k), (substGate subst g).arity = g.arity := fun g ↦ by
    cases g <;> simp [substGate]
  have hwc : (substWires P subst C).wireCount = P.wireCount + C.wireCount := by
    rw [wireCount_def, wireCount_def, wireCount_def]
    change (∑ k : Fin (P.size + C.size), ((substWires P subst C).gates k).arity) = _
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg ThresholdGate.arity
        (gates_substWires_lt P subst C ⟨i.val, by rw [size_substWires]; omega⟩ i.isLt)
    · exact Finset.sum_congr rfl fun j _ ↦ (congrArg ThresholdGate.arity
        (gates_substWires_add P subst C j.val j.isLt)).trans (har _)
  simp only [totalSize_def, size_substWires, hwc]; omega

private lemma gateVal_substWires_lt (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (v : α → Bool) (i : Fin P.size) :
    (substWires P subst C).gateVal v ⟨i.val, by rw [size_substWires]; omega⟩ = P.gateVal v i :=
  gateVal_congr_prefix (by rw [size_substWires]; exact Nat.le_add_right _ _) le_rfl
    (fun s hs ↦ gates_substWires_lt P subst C ⟨s, by rw [size_substWires]; omega⟩ hs)
    v i.val i.isLt

private lemma wireVal_substWires_left (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (v : α → Bool) (w : Wire α P.size) :
    (substWires P subst C).wireVal v (by rw [size_substWires]; exact Nat.le_add_right _ _) w =
      P.wireVal v le_rfl w := by
  rw [wireVal_def, wireVal_def]; congr 1; ext i; exact gateVal_substWires_lt P subst C v i

/-- Substituting wires via `substWires P subst C` evaluates `C` at the wire values of `P`. -/
@[simp, grind =] lemma eval_substWires (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (v : α → Bool) :
    (substWires P subst C).eval v = C.eval (fun b ↦ P.wireVal v le_rfl (subst b)) := by
  have hR : ∀ j : Fin C.size,
      (substWires P subst C).gateVal v ⟨P.size + j.val, by rw [size_substWires]; omega⟩ =
        C.gateVal (fun b ↦ P.wireVal v le_rfl (subst b)) j := fun ⟨m, hm⟩ ↦ by
    dsimp only; induction m using Nat.strongRecOn with | ind r ih =>
      rw [gateVal_eq, gateVal_eq, gates_substWires_add P subst C r hm]
      exact evalVal_substGate (k := r) P subst v _ _ (gateVal_substWires_lt P subst C v)
        (fun i ↦ ih i.val i.isLt (Nat.lt_trans i.isLt hm)) (C.gates ⟨r, hm⟩)
  rw [eval_def, eval_def, wireVal_def, wireVal_def]
  exact evalVal_substWire P subst v _ _ (gateVal_substWires_lt P subst C v) hR C.output

private lemma gateDepth_substWires_lt (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (i : Fin P.size) :
    (substWires P subst C).gateDepth ⟨i.val, by rw [size_substWires]; omega⟩ = P.gateDepth i :=
  gateDepth_congr_prefix (by rw [size_substWires]; exact Nat.le_add_right _ _) le_rfl
    (fun s hs ↦ gates_substWires_lt P subst C ⟨s, by rw [size_substWires]; omega⟩ hs) i.val i.isLt

private lemma wireDepth_substWires_left (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) (w : Wire α P.size) :
    (substWires P subst C).wireDepth (by rw [size_substWires]; exact Nat.le_add_right _ _) w =
      P.wireDepth le_rfl w := by
  rw [wireDepth_def, wireDepth_def]; congr 1; ext i; exact gateDepth_substWires_lt P subst C i

/-- Substituting wires of depth at most $D$ increases combinational depth by at most $D$. -/
lemma depth_substWires_le (P : ThresholdCircuit α) (subst : β → Wire α P.size)
    (C : ThresholdCircuit β) {D : ℕ} (hD : ∀ b, P.wireDepth le_rfl (subst b) ≤ D) :
    (substWires P subst C).depth ≤ C.depth + D := by
  have hR : ∀ j : Fin C.size,
      (substWires P subst C).gateDepth ⟨P.size + j.val, by rw [size_substWires]; omega⟩ ≤
        C.gateDepth j + D := fun ⟨m, hm⟩ ↦ by
    dsimp only; induction m using Nat.strongRecOn with | ind r ih =>
      rw [gateDepth_eq, gateDepth_eq, gates_substWires_add P subst C r hm]
      exact depthVal_substGate (k := r) P subst hD _ _ (gateDepth_substWires_lt P subst C)
        (fun i ↦ ih i.val i.isLt (Nat.lt_trans i.isLt hm)) (C.gates ⟨r, hm⟩)
  rw [depth_def, depth_def, wireDepth_def, wireDepth_def]
  exact depthVal_substWire P subst hD _ _ (gateDepth_substWires_lt P subst C) hR C.output

private structure PackAcc (α : Type*) (m : ℕ) where
  circuit : ThresholdCircuit α
  wires : Fin m → Wire α circuit.size

private def packAux {α : Type*} : {m : ℕ} → (Fin m → ThresholdCircuit α) → PackAcc α m
  | 0, _ => ⟨const false, Fin.elim0⟩
  | m + 1, D =>
    let prev := packAux (fun i : Fin m ↦ D i.castSucc); let last := D (Fin.last m)
    let comb := substWires prev.circuit Wire.input last
    ⟨comb, Fin.lastCases ((substWire Wire.input last.output).castLE
        (by simp only [comb, size_substWires]; exact le_rfl))
      (fun i ↦ (prev.wires i).castLE (by simp only [comb, size_substWires]; omega))⟩

/-- Packs a finite tuple `D : Fin m → ThresholdCircuit α` into a single shared circuit. -/
def pack {m : ℕ} (D : Fin m → ThresholdCircuit α) : ThresholdCircuit α := (packAux D).circuit

/-- Designated output wire inside `pack D` carrying the output of subcircuit `D i`. -/
def packWire {m : ℕ} (D : Fin m → ThresholdCircuit α) (i : Fin m) :
    Wire α (pack D).size := (packAux D).wires i

private lemma packAux_spec {m : ℕ} (D : Fin m → ThresholdCircuit α) :
    let pk := packAux D
    pk.circuit.size = (∑ i : Fin m, (D i).size) ∧
      pk.circuit.totalSize = (∑ i : Fin m, (D i).totalSize) ∧
      (∀ (i : Fin m) (v : α → Bool), pk.circuit.wireVal v le_rfl (pk.wires i) = (D i).eval v) ∧
      (∀ i : Fin m, pk.circuit.wireDepth le_rfl (pk.wires i) ≤ (D i).depth) := by
  induction m with
  | zero => exact ⟨by simp [packAux], by simp [packAux], fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨hsz, hts, hval, hdep⟩ := ih (fun i : Fin m ↦ D i.castSucc)
    dsimp only [packAux]; refine ⟨?_, ?_, fun i v ↦ ?_, fun i ↦ ?_⟩
    · rw [size_substWires, Fin.sum_univ_castSucc, ← hsz]
    · rw [totalSize_substWires, Fin.sum_univ_castSucc, ← hts]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.lastCases_last, wireVal_castLE]
        change (substWires _ Wire.input _).eval v = _; rw [eval_substWires]; simp [wireVal_input]
      · simp only [Fin.lastCases_castSucc, wireVal_castLE]
        exact (wireVal_substWires_left _ Wire.input _ v _).trans (hval j v)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.lastCases_last, wireDepth_castLE]
        change (substWires _ Wire.input _).depth ≤ _
        exact (depth_substWires_le _ Wire.input _ (by simp)).trans_eq (Nat.add_zero _)
      · simp only [Fin.lastCases_castSucc, wireDepth_castLE]
        exact le_trans (wireDepth_substWires_left _ Wire.input _ _).le (hdep j)

/-- Gate count of `pack D` equals the sum of subcircuit gate counts. -/
@[simp, grind =] lemma size_pack {m : ℕ} (D : Fin m → ThresholdCircuit α) :
    (pack D).size = ∑ i : Fin m, (D i).size := (packAux_spec D).1

/-- Total size of `pack D` equals the sum of subcircuit total sizes. -/
@[simp, grind =] lemma totalSize_pack {m : ℕ} (D : Fin m → ThresholdCircuit α) :
    (pack D).totalSize = ∑ i : Fin m, (D i).totalSize := (packAux_spec D).2.1

/-- Output wire `packWire D i` evaluates inside `pack D` to `(D i).eval v`. -/
@[simp, grind =] lemma wireVal_packWire {m : ℕ} (D : Fin m → ThresholdCircuit α) (i : Fin m)
    (v : α → Bool) : (pack D).wireVal v le_rfl (packWire D i) = (D i).eval v :=
  (packAux_spec D).2.2.1 i v

/-- Output wire `packWire D i` has combinational depth at most `(D i).depth`. -/
lemma wireDepth_packWire_le {m : ℕ} (D : Fin m → ThresholdCircuit α) (i : Fin m) :
    (pack D).wireDepth le_rfl (packWire D i) ≤ (D i).depth := (packAux_spec D).2.2.2 i

/-- Composes outer `C : ThresholdCircuit (Fin m)` with inner `D : Fin m → ThresholdCircuit α`. -/
def composeFin {m : ℕ} (C : ThresholdCircuit (Fin m)) (D : Fin m → ThresholdCircuit α) :
    ThresholdCircuit α := substWires (pack D) (packWire D) C

/-- Gate size of `composeFin C D` equals `(∑ i, (D i).size) + C.size`. -/
@[simp, grind =] lemma size_composeFin {m : ℕ} (C : ThresholdCircuit (Fin m))
    (D : Fin m → ThresholdCircuit α) :
    (composeFin C D).size = (∑ i : Fin m, (D i).size) + C.size := by
  simp only [composeFin, size_substWires, size_pack]

/-- Total size of `composeFin C D` equals `(∑ i, (D i).totalSize) + C.totalSize`. -/
@[simp, grind =] lemma totalSize_composeFin {m : ℕ} (C : ThresholdCircuit (Fin m))
    (D : Fin m → ThresholdCircuit α) :
    (composeFin C D).totalSize = (∑ i : Fin m, (D i).totalSize) + C.totalSize := by
  simp only [composeFin, totalSize_substWires, totalSize_pack]

/-- Evaluation of `composeFin C D` equals `C.eval (fun i ↦ (D i).eval v)`. -/
@[simp, grind =] lemma eval_composeFin {m : ℕ} (C : ThresholdCircuit (Fin m))
    (D : Fin m → ThresholdCircuit α) (v : α → Bool) :
    (composeFin C D).eval v = C.eval (fun i ↦ (D i).eval v) := by
  simp only [composeFin, eval_substWires, wireVal_packWire]

/-- Combinational depth of `composeFin C D` is at most `C.depth + max_i (D i).depth`. -/
lemma depth_composeFin_le {m : ℕ} (C : ThresholdCircuit (Fin m))
    (D : Fin m → ThresholdCircuit α) :
    (composeFin C D).depth ≤ C.depth + Finset.univ.sup (fun i : Fin m ↦ (D i).depth) :=
  depth_substWires_le (pack D) (packWire D) C fun i ↦ le_trans (wireDepth_packWire_le D i)
    (Finset.le_sup (f := fun j : Fin m ↦ (D j).depth) (Finset.mem_univ i))

end Combinators

end ThresholdCircuit

/-! ### Embeddings from De Morgan Circuits and Formulas -/

namespace Gate

/-- Embeds a fan-in-2 De Morgan gate `Gate α k` into `ThresholdGate α k`. -/
def toThresholdGate {α : Type*} {k : ℕ} : Gate α k → ThresholdGate α k
  | .compl w => .compl w | .inf w₁ w₂ => .conj [w₁, w₂] | .sup w₁ w₂ => .disj [w₁, w₂]

/-- Every embedded De Morgan gate has threshold arity at most $2$. -/
lemma arity_toThresholdGate_le {α : Type*} {k : ℕ} (g : Gate α k) :
    g.toThresholdGate.arity ≤ 2 := by cases g <;> simp [toThresholdGate]

/-- Boolean evaluation is preserved by `Gate.toThresholdGate`. -/
@[simp, grind =] lemma evalVal_toThresholdGate {α : Type*} {k : ℕ} (g : Gate α k)
    (v : α → Bool) (prev : Fin k → Bool) :
    g.toThresholdGate.evalVal v prev = g.evalVal v prev := by cases g <;> simp [toThresholdGate]

/-- Combinational depth is preserved identically by `Gate.toThresholdGate`. -/
@[simp, grind =] lemma depthVal_toThresholdGate {α : Type*} {k : ℕ} (g : Gate α k)
    (prev : Fin k → ℕ) : g.toThresholdGate.depthVal prev = g.depthVal prev := by
  cases g <;> simp [toThresholdGate]

end Gate

namespace Circuit

variable {α : Type*}

/-- Embeds a straight-line De Morgan circuit into `ThresholdCircuit α`. -/
def toThresholdCircuit (C : Circuit α) : ThresholdCircuit α :=
  ⟨C.size, fun k ↦ (C.gates k).toThresholdGate, C.output⟩

/-- `Circuit.toThresholdCircuit` preserves gate count. -/
@[simp, grind =] lemma size_toThresholdCircuit (C : Circuit α) :
    C.toThresholdCircuit.size = C.size := by rfl

/-- `Circuit.toThresholdCircuit` has total size at most `3 * C.size`. -/
lemma totalSize_toThresholdCircuit_le (C : Circuit α) :
    C.toThresholdCircuit.totalSize ≤ 3 * C.size := by
  rw [ThresholdCircuit.totalSize_def, size_toThresholdCircuit, ThresholdCircuit.wireCount_def]
  have hw : (∑ k : Fin C.size, ((C.gates k).toThresholdGate).arity) ≤ 2 * C.size :=
    le_trans (Finset.sum_le_sum fun k _ ↦ (C.gates k).arity_toThresholdGate_le)
      (by simp [Nat.mul_comm])
  change C.size + (∑ k : Fin C.size, ((C.gates k).toThresholdGate).arity) ≤ 3 * C.size; omega

/-- `Circuit.toThresholdCircuit` preserves Boolean evaluation identically. -/
@[simp, grind =] lemma eval_toThresholdCircuit (C : Circuit α) (v : α → Bool) :
    C.toThresholdCircuit.eval v = C.eval v := by
  have hg : ∀ (k : ℕ) (hk : k < C.size),
      C.toThresholdCircuit.gateVal v ⟨k, hk⟩ = C.gateVal v ⟨k, hk⟩ := fun k hk ↦ by
    induction k using Nat.strongRecOn with | ind n ih =>
      rw [ThresholdCircuit.gateVal_eq, gateVal_eq]; dsimp only [toThresholdCircuit]
      rw [Gate.evalVal_toThresholdGate]; congr 1; ext j; exact ih j.val j.isLt _
  rw [ThresholdCircuit.eval_def, eval_def, ThresholdCircuit.wireVal_def, wireVal_def]
  congr 1; ext j; exact hg j.val j.isLt

/-- `Circuit.toThresholdCircuit` preserves combinational depth identically. -/
@[simp, grind =] lemma depth_toThresholdCircuit (C : Circuit α) :
    C.toThresholdCircuit.depth = C.depth := by
  have hg : ∀ (k : ℕ) (hk : k < C.size),
      C.toThresholdCircuit.gateDepth ⟨k, hk⟩ = C.gateDepth ⟨k, hk⟩ := fun k hk ↦ by
    induction k using Nat.strongRecOn with | ind n ih =>
      rw [ThresholdCircuit.gateDepth_eq, gateDepth_eq]; dsimp only [toThresholdCircuit]
      rw [Gate.depthVal_toThresholdGate]; congr 1; ext j; exact ih j.val j.isLt _
  rw [ThresholdCircuit.depth_def, depth_def, ThresholdCircuit.wireDepth_def, wireDepth_def]
  congr 1; ext j; exact hg j.val j.isLt

end Circuit

namespace Formula

/-- Compiles a De Morgan formula `φ : Formula α` into an equivalent `ThresholdCircuit α`. -/
def toThresholdCircuit {α : Type*} (φ : Formula α) : ThresholdCircuit α :=
  φ.toCircuit.toThresholdCircuit

/-- `Formula.toThresholdCircuit` preserves Boolean evaluation. -/
@[simp, grind =] lemma eval_toThresholdCircuit {α : Type*} (φ : Formula α) (v : α → Bool) :
    φ.toThresholdCircuit.eval v = φ.eval v := by
  rw [toThresholdCircuit, Circuit.eval_toThresholdCircuit, eval_toCircuit]

/-- `Formula.toThresholdCircuit` preserves depth identically. -/
@[simp, grind =] lemma depth_toThresholdCircuit {α : Type*} (φ : Formula α) :
    φ.toThresholdCircuit.depth = φ.depth := by
  rw [toThresholdCircuit, Circuit.depth_toThresholdCircuit, depth_toCircuit]

/-- `Formula.toThresholdCircuit` has gate size equal to `φ.gateSize`. -/
@[simp, grind =] lemma size_toThresholdCircuit {α : Type*} (φ : Formula α) :
    φ.toThresholdCircuit.size = φ.gateSize := by
  rw [toThresholdCircuit, Circuit.size_toThresholdCircuit, size_toCircuit]

/-- `Formula.toThresholdCircuit` has total size at most `3 * φ.gateSize`. -/
lemma totalSize_toThresholdCircuit_le {α : Type*} (φ : Formula α) :
    φ.toThresholdCircuit.totalSize ≤ 3 * φ.gateSize := by
  rw [toThresholdCircuit, ← size_toCircuit]; exact φ.toCircuit.totalSize_toThresholdCircuit_le

/-- Every De Morgan formula satisfies `φ.gateSize + 1 ≤ 2 ^ φ.depth`. -/
lemma gateSize_add_one_le_two_pow_depth {α : Type*} (φ : Formula α) :
    φ.gateSize + 1 ≤ 2 ^ φ.depth := by
  induction φ with
  | bot | top | var _ => simp
  | compl φ₁ ih =>
    simp only [gateSize_compl, depth_compl, pow_succ]
    have : 1 ≤ 2 ^ φ₁.depth := Nat.one_le_two_pow; omega
  | inf φ₁ φ₂ ih₁ ih₂ | sup φ₁ φ₂ ih₁ ih₂ =>
    simp only [gateSize_inf, gateSize_sup, depth_inf, depth_sup, pow_succ]
    have h₁ := Nat.pow_le_pow_right (by omega : 0 < 2) (le_max_left φ₁.depth φ₂.depth)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < 2) (le_max_right φ₁.depth φ₂.depth); omega

/-- Gate count of a De Morgan formula never exceeds $2^{\mathrm{depth}(\varphi)}$. -/
lemma gateSize_le_two_pow_depth {α : Type*} (φ : Formula α) : φ.gateSize ≤ 2 ^ φ.depth := by
  have := φ.gateSize_add_one_le_two_pow_depth; omega

end Formula

/-! ### Logarithmic-Width Lookup-Table Synthesis -/

section LookupTable

/-- Boolean valuation on `Fin k` encoded by bit positions of `m : ℕ`. -/
def bitsToAssignment (k m : ℕ) : Fin k → Bool := fun i ↦ m.testBit i.val

private def assignmentToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0 | k + 1, v => (v 0).toNat + 2 * assignmentToNat (fun i : Fin k ↦ v i.succ)

private lemma assignmentToNat_spec :
    ∀ {k : ℕ} (v : Fin k → Bool), assignmentToNat v < 2 ^ k ∧
      ∀ i : Fin k, (assignmentToNat v).testBit i.val = v i
  | 0, _ => ⟨by simp [assignmentToNat], fun i ↦ i.elim0⟩
  | k + 1, v => by
    obtain ⟨hlt, htb⟩ := assignmentToNat_spec (fun i : Fin k ↦ v i.succ)
    refine ⟨by simp only [assignmentToNat, pow_succ]; cases v 0 <;> simp <;> omega, fun i ↦ ?_⟩
    refine Fin.cases (by simp [assignmentToNat]; cases v 0 <;> simp) (fun j ↦ ?_) i
    simp only [assignmentToNat, Fin.val_succ, Nat.testBit_succ]
    have hdiv : ((v 0).toNat + 2 * assignmentToNat (fun r : Fin k ↦ v r.succ)) / 2 =
        assignmentToNat (fun r : Fin k ↦ v r.succ) := by cases v 0 <;> simp; omega
    simpa [hdiv] using htb j

private def lookupAccepts (k : ℕ) (f : (Fin k → Bool) → Bool) : List ℕ :=
  (List.range (2 ^ k)).filter (fun m ↦ f (bitsToAssignment k m))

private def lookupTermWires (k m s : ℕ) (hs : k ≤ s) : List (Wire (Fin k) s) :=
  (List.finRange k).map (fun i ↦ if m.testBit i.val then .input i else .gate (i.castLE hs))

/-- Depth-3 DNF threshold circuit computing an arbitrary $k$-bit Boolean table
`f : (Fin k → Bool) → Bool`. -/
def lookupTableCircuit (k : ℕ) (f : (Fin k → Bool) → Bool) : ThresholdCircuit (Fin k) :=
  let accepts := lookupAccepts k f
  { size := k + accepts.length + 1
    gates := fun idx ↦
      if hi : idx.val < k then .compl (.input ⟨idx.val, hi⟩)
      else if ht : idx.val < k + accepts.length then
        .conj (lookupTermWires k (accepts[idx.val - k]'(by omega)) idx.val (Nat.not_lt.mp hi))
      else .disj ((List.finRange accepts.length).map (fun j ↦
        .gate ⟨k + j.val, by have := j.isLt; have := Nat.not_lt.mp ht; omega⟩))
    output := .gate (Fin.last (k + accepts.length)) }

private lemma lookupTableCircuit_size (k : ℕ) (f : (Fin k → Bool) → Bool) :
    (lookupTableCircuit k f).size = k + (lookupAccepts k f).length + 1 := rfl

private lemma lookupTableCircuit_gate_lt (k : ℕ) (f : (Fin k → Bool) → Bool)
    (i : ℕ) (hi : i < k) : (lookupTableCircuit k f).gates ⟨i, by
      rw [lookupTableCircuit_size]; omega⟩ = .compl (.input ⟨i, hi⟩) := by
  simp [lookupTableCircuit, hi]

private lemma lookupTableCircuit_gate_mid (k : ℕ) (f : (Fin k → Bool) → Bool)
    (j : ℕ) (hj : j < (lookupAccepts k f).length) :
    (lookupTableCircuit k f).gates ⟨k + j, by rw [lookupTableCircuit_size]; omega⟩ =
      .conj (lookupTermWires k (lookupAccepts k f)[j] (k + j) (Nat.le_add_right k j)) := by
  simp only [lookupTableCircuit, show ¬ k + j < k by omega, ↓reduceDIte,
    show k + j < k + (lookupAccepts k f).length by omega, Nat.add_sub_cancel_left]

private lemma lookupTableCircuit_gate_last (k : ℕ) (f : (Fin k → Bool) → Bool) :
    (lookupTableCircuit k f).gates
        ⟨k + (lookupAccepts k f).length, by rw [lookupTableCircuit_size]; omega⟩ =
      .disj ((List.finRange (lookupAccepts k f).length).map
        (fun j ↦ .gate (Fin.natAdd k j))) := by
  simp only [lookupTableCircuit, show ¬ k + (lookupAccepts k f).length < k by omega, ↓reduceDIte,
    lt_self_iff_false]; rfl

/-- `lookupTableCircuit k f` computes `f` on every input `v : Fin k → Bool`. -/
@[simp, grind =] lemma eval_lookupTableCircuit (k : ℕ) (f : (Fin k → Bool) → Bool)
    (v : Fin k → Bool) : (lookupTableCircuit k f).eval v = f v := by
  have hnot : ∀ i : Fin k,
      (lookupTableCircuit k f).gateVal v ⟨i.val, by rw [lookupTableCircuit_size]; omega⟩ =
        !(v i) := fun i ↦ by
    rw [ThresholdCircuit.gateVal_eq, lookupTableCircuit_gate_lt k f i.val i.isLt]; simp
  have hterm : ∀ (j : ℕ) (hj : j < (lookupAccepts k f).length),
      (lookupTableCircuit k f).gateVal v ⟨k + j, by rw [lookupTableCircuit_size]; omega⟩ =
        decide (v = bitsToAssignment k (lookupAccepts k f)[j]) := fun j hj ↦ by
    rw [ThresholdCircuit.gateVal_eq, lookupTableCircuit_gate_mid k f j hj]
    simp only [ThresholdGate.evalVal_conj, lookupTermWires, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, funext_iff, bitsToAssignment]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i; split_ifs at hi with hbit
      · simp only [Wire.evalVal_input] at hi; rw [hi, hbit]
      · simp only [Wire.evalVal_gate, Fin.val_castLE] at hi
        rw [hnot i] at hi; cases hvi : v i <;> simp_all
    · split_ifs with hbit
      · simp [h i, hbit]
      · rw [Wire.evalVal_gate]; simp [hnot i, h i, hbit]
  change (lookupTableCircuit k f).gateVal v
      ⟨k + (lookupAccepts k f).length, by rw [lookupTableCircuit_size]; omega⟩ = _
  rw [ThresholdCircuit.gateVal_eq, lookupTableCircuit_gate_last k f, ThresholdGate.evalVal_disj,
    List.any_map]
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Function.comp_def, List.mem_finRange,
    true_and, Wire.evalVal_gate, Fin.val_natAdd]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨j, hj⟩
    have hEq := decide_eq_true_eq.mp ((hterm j.val j.isLt).symm.trans (by simpa using hj))
    simpa [hEq] using (List.mem_filter.mp (List.getElem_mem j.isLt)).2
  · have hsp := assignmentToNat_spec v
    have hbm : bitsToAssignment k (assignmentToNat v) = v := funext hsp.2
    have hm : assignmentToNat v ∈ lookupAccepts k f := List.mem_filter.mpr
      ⟨List.mem_range.mpr hsp.1, by simpa [hbm] using hv⟩
    rcases List.mem_iff_getElem.mp hm with ⟨j, hj, heq⟩
    refine ⟨⟨j, hj⟩, ?_⟩; rw [hterm j hj, heq, hbm]; simp

/-- `lookupTableCircuit k f` has combinational depth at most $3$. -/
lemma depth_lookupTableCircuit_le (k : ℕ) (f : (Fin k → Bool) → Bool) :
    (lookupTableCircuit k f).depth ≤ 3 := by
  have hd1 : ∀ i : Fin k,
      (lookupTableCircuit k f).gateDepth ⟨i.val, by rw [lookupTableCircuit_size]; omega⟩ = 1 :=
    fun i ↦ by
      rw [ThresholdCircuit.gateDepth_eq, lookupTableCircuit_gate_lt k f i.val i.isLt]; simp
  have hd2 : ∀ (j : ℕ) (hj : j < (lookupAccepts k f).length),
      (lookupTableCircuit k f).gateDepth ⟨k + j, by rw [lookupTableCircuit_size]; omega⟩ ≤ 2 :=
    fun j hj ↦ by
      rw [ThresholdCircuit.gateDepth_eq, lookupTableCircuit_gate_mid k f j hj]
      simp only [ThresholdGate.depthVal_conj, lookupTermWires, List.map_map, Function.comp_def]
      refine Nat.add_le_add_right (foldr_max_le_iff.mpr fun d hd ↦ ?_) 1
      rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
      by_cases hbit : (lookupAccepts k f)[j].testBit i.val
      · simp [hbit]
      · simp only [hbit]
        change (lookupTableCircuit k f).gateDepth ⟨i.val, _⟩ ≤ 1; exact (hd1 i).le
  change (lookupTableCircuit k f).gateDepth
      ⟨k + (lookupAccepts k f).length, by rw [lookupTableCircuit_size]; omega⟩ ≤ 3
  rw [ThresholdCircuit.gateDepth_eq, lookupTableCircuit_gate_last k f]
  simp only [ThresholdGate.depthVal_disj, List.map_map, Function.comp_def, Wire.depthVal_gate,
    Fin.val_natAdd]
  refine Nat.add_le_add_right (foldr_max_le_iff.mpr fun d hd ↦ ?_) 1
  rcases List.mem_map.mp hd with ⟨j, _, rfl⟩; exact hd2 j.val j.isLt

/-- `lookupTableCircuit k f` has total size at most `(k + 2 ^ k + 1) ^ 2`. -/
lemma totalSize_lookupTableCircuit_le (k : ℕ) (f : (Fin k → Bool) → Bool) :
    (lookupTableCircuit k f).totalSize ≤ (k + 2 ^ k + 1) ^ 2 := by
  have hacc : (lookupAccepts k f).length ≤ 2 ^ k := by
    simpa [lookupAccepts] using
      List.length_filter_le (fun m ↦ f (bitsToAssignment k m)) (List.range (2 ^ k))
  have hsz : (lookupTableCircuit k f).size ≤ k + 2 ^ k + 1 := by
    rw [lookupTableCircuit_size]; omega
  have har : ∀ idx : Fin (lookupTableCircuit k f).size,
      ((lookupTableCircuit k f).gates idx).arity ≤ k + 2 ^ k := fun idx ↦ by
    have h1 : 1 ≤ k + 2 ^ k := Nat.le_add_left_of_le Nat.one_le_two_pow
    simp only [lookupTableCircuit]; split_ifs <;> simp [lookupTermWires] <;> omega
  have hwc :
      (lookupTableCircuit k f).wireCount ≤ (lookupTableCircuit k f).size * (k + 2 ^ k) := by
    rw [ThresholdCircuit.wireCount_def]
    exact le_trans (Finset.sum_le_sum fun idx _ ↦ har idx) (by simp)
  rw [ThresholdCircuit.totalSize_def]
  calc (lookupTableCircuit k f).size + (lookupTableCircuit k f).wireCount
    _ ≤ (k + 2 ^ k + 1) + (k + 2 ^ k + 1) * (k + 2 ^ k) :=
      Nat.add_le_add hsz (le_trans hwc (Nat.mul_le_mul_right _ hsz))
    _ = (k + 2 ^ k + 1) ^ 2 := by rw [sq]; ring

/-- Exponential-to-polynomial bound
$2^{a \lceil \log_2(n + 2) \rceil + b} \le (n + 2)^{2a + b}$. -/
lemma two_pow_clog_sq_bound (a b n : ℕ) :
    2 ^ (a * Nat.clog 2 (n + 2) + b) ≤ (n + 2) ^ (2 * a + b) := by
  have hpos : 0 < Nat.clog 2 (n + 2) := by
    by_contra h0; have h0' : Nat.clog 2 (n + 2) = 0 := Nat.eq_zero_of_not_pos h0
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 2); rw [h0', pow_zero] at hle; omega
  have hlt := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 2)
  rw [Nat.pred_eq_sub_one] at hlt
  have hmul : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (n + 2) = (Nat.clog 2 (n + 2) - 1) + 1 by omega, pow_succ']
  have hsq : 2 ^ Nat.clog 2 (n + 2) ≤ (n + 2) ^ 2 :=
    le_trans (by omega : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2))
      (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  calc 2 ^ (a * Nat.clog 2 (n + 2) + b)
    _ = (2 ^ Nat.clog 2 (n + 2)) ^ a * 2 ^ b := by rw [pow_add, pow_mul']
    _ ≤ ((n + 2) ^ 2) ^ a * (n + 2) ^ b :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hsq a) (Nat.pow_le_pow_left (by omega) b)
    _ = (n + 2) ^ (2 * a + b) := by rw [← pow_mul, ← pow_add]

/-- Any table family of logarithmic width `k n ≤ c * Nat.clog 2 (n + 2) + c₀` admits depth-3
`lookupTableCircuit`s of uniform polynomial total size `(n + 2) ^ C`. -/
lemma exists_poly_totalSize_lookupTableCircuit (k : ℕ → ℕ) (c c₀ : ℕ)
    (hk : ∀ n, k n ≤ c * Nat.clog 2 (n + 2) + c₀) (f : ∀ n, (Fin (k n) → Bool) → Bool) :
    ∃ C : ℕ, ∀ n, (lookupTableCircuit (k n) (f n)).totalSize ≤ (n + 2) ^ C := by
  let M := max (c + c₀ + 2) (2 * c + c₀) + 1; refine ⟨2 * M, fun n ↦ ?_⟩
  have hclog : Nat.clog 2 (n + 2) ≤ n + 2 :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n + 2); omega)
  have hmul : c + c₀ + 1 ≤ (n + 2) ^ (c + c₀ + 1) := by
    have : c + c₀ + 1 ≤ 2 ^ (c + c₀ + 1) := by
      induction c + c₀ with | zero => decide | succ m ih => rw [pow_succ']; omega
    exact le_trans this (Nat.pow_le_pow_left (by omega) _)
  have hlin : k n + 1 ≤ (n + 2) ^ (c + c₀ + 2) :=
    calc k n + 1 ≤ c * Nat.clog 2 (n + 2) + (c₀ + 1) := by have := hk n; omega
      _ ≤ c * (n + 2) + (c₀ + 1) * (n + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hclog) (Nat.le_mul_of_pos_right _ (by omega))
      _ = (c + c₀ + 1) * (n + 2) := by ring
      _ ≤ (n + 2) ^ (c + c₀ + 1) * (n + 2) := Nat.mul_le_mul_right _ hmul
      _ = (n + 2) ^ (c + c₀ + 2) := by rw [← pow_succ]
  have hpow : 2 ^ k n ≤ (n + 2) ^ (2 * c + c₀) :=
    le_trans (Nat.pow_le_pow_right (by decide) (hk n)) (two_pow_clog_sq_bound c c₀ n)
  have hsum : k n + 2 ^ k n + 1 ≤ (n + 2) ^ M := by
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : c + c₀ + 2 ≤ M - 1)
    have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : 2 * c + c₀ ≤ M - 1)
    calc k n + 2 ^ k n + 1 ≤ 2 * (n + 2) ^ (M - 1) := by omega
      _ ≤ (n + 2) * (n + 2) ^ (M - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ M := by rw [← pow_succ', show M - 1 + 1 = M by omega]
  calc (lookupTableCircuit (k n) (f n)).totalSize
    _ ≤ (k n + 2 ^ k n + 1) ^ 2 := totalSize_lookupTableCircuit_le (k n) (f n)
    _ ≤ ((n + 2) ^ M) ^ 2 := Nat.pow_le_pow_left hsum 2
    _ = (n + 2) ^ (2 * M) := by rw [← pow_mul, Nat.mul_comm]

end LookupTable

end BooleanCircuit

/-! ### Nonuniform `TC0`, `NC1`, Composition Closure, and `AND` Witnesses -/

namespace Computability

open BooleanCircuit

/-- Nonuniform constant-depth polynomial-size threshold circuit complexity class `TC0`. -/
def InTC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (d c : ℕ) (C : ∀ n, ThresholdCircuit (Fin n)), (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).totalSize ≤ (n + 2) ^ c) ∧ (∀ n x, (C n).eval x = L n x)

/-- Definitional unfolding of `Computability.InTC0`. -/
lemma inTC0_def (L : (n : ℕ) → (Fin n → Bool) → Bool) : InTC0 L =
    ∃ (d c : ℕ) (C : ∀ n, ThresholdCircuit (Fin n)), (∀ n, (C n).depth ≤ d) ∧
      (∀ n, (C n).totalSize ≤ (n + 2) ^ c) ∧ (∀ n x, (C n).eval x = L n x) := by rfl

/-- Equivalence unfolding `Computability.InTC0`. -/
@[simp, grind =] lemma inTC0_iff {L : (n : ℕ) → (Fin n → Bool) → Bool} : InTC0 L ↔
    ∃ (d c : ℕ) (C : ∀ n, ThresholdCircuit (Fin n)), (∀ n, (C n).depth ≤ d) ∧
      (∀ n, (C n).totalSize ≤ (n + 2) ^ c) ∧ (∀ n x, (C n).eval x = L n x) := Iff.rfl

/-- Open complexity-theoretic conjecture asserting $\mathrm{TC}^0 = \mathrm{NC}^1$. -/
def TC0EqNC1 : Prop := ∀ L, InTC0 L ↔ BooleanCircuit.InNC1 L

/-- Definitional unfolding of `Computability.TC0EqNC1`. -/
lemma tc0EqNC1_def : TC0EqNC1 = ∀ L, InTC0 L ↔ BooleanCircuit.InNC1 L := by rfl

/-- Equivalence unfolding `Computability.TC0EqNC1`. -/
@[simp, grind =] lemma tc0EqNC1_iff :
    TC0EqNC1 ↔ ∀ L, InTC0 L ↔ BooleanCircuit.InNC1 L := Iff.rfl

/-- Open complexity-theoretic conjecture asserting $\mathrm{TC}^0 \ne \mathrm{NC}^1$. -/
def TC0NeNC1 : Prop := ¬ TC0EqNC1

/-- Definitional unfolding of `Computability.TC0NeNC1`. -/
lemma tc0NeNC1_def : TC0NeNC1 = ¬ TC0EqNC1 := by rfl

/-- Equivalence unfolding `Computability.TC0NeNC1`. -/
@[simp, grind =] lemma tc0NeNC1_iff : TC0NeNC1 ↔ ¬ TC0EqNC1 := Iff.rfl

private lemma clog_add_two_le (n : ℕ) :
    Nat.clog 2 (n + 2) ≤ 2 * (Nat.clog 2 (max n 1) + 1) := by
  have hm1 : 1 ≤ max n 1 := le_max_right n 1
  have h4m : n + 2 ≤ 4 * max n 1 := by
    cases n with
    | zero => decide
    | succ k => have : max (k + 1) 1 = k + 1 := max_eq_left (by omega); omega
  have hpow : 4 * max n 1 ≤ 2 ^ (Nat.clog 2 (max n 1) + 2) := by
    rw [pow_add, mul_comm _ (2 ^ 2)]
    exact Nat.mul_le_mul_left 4 (Nat.le_pow_clog (by decide) (max n 1))
  have hclog : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (max n 1) + 2 :=
    le_trans (Nat.clog_mono_right 2 h4m) (Nat.clog_le_of_le_pow hpow)
  omega

/-- Any formula family of depth $O(\log n)$ automatically witnesses `BooleanCircuit.InNC1`. -/
lemma inNC1_of_depth_le_clog {L : (n : ℕ) → (Fin n → Bool) → Bool}
    (c₁ c₂ : ℕ) (φ : ∀ n, Formula (Fin n))
    (hdep : ∀ n, (φ n).depth ≤ c₁ * Nat.clog 2 (n + 2) + c₂)
    (heval : ∀ n x, (φ n).eval x = L n x) : BooleanCircuit.InNC1 L := by
  let k := 2 * c₁ + c₂
  refine BooleanCircuit.inNC1_iff.mpr ⟨k, 2 ^ k, k, fun n ↦ ⟨(φ n).toCircuit, ?_, ?_, ?_⟩⟩
  · rw [Formula.depth_toCircuit]
    have hc := clog_add_two_le n
    have h1 : c₁ * Nat.clog 2 (n + 2) ≤ c₁ * (2 * (Nat.clog 2 (max n 1) + 1)) :=
      Nat.mul_le_mul_left c₁ hc
    have h2 : c₂ ≤ c₂ * (Nat.clog 2 (max n 1) + 1) :=
      Nat.le_mul_of_pos_right c₂ (Nat.succ_pos _)
    calc (φ n).depth ≤ c₁ * Nat.clog 2 (n + 2) + c₂ := hdep n
      _ ≤ c₁ * (2 * (Nat.clog 2 (max n 1) + 1)) + c₂ * (Nat.clog 2 (max n 1) + 1) :=
        Nat.add_le_add h1 h2
      _ = k * (Nat.clog 2 (max n 1) + 1) := by dsimp [k]; ring
  · rw [Formula.size_toCircuit]
    have hg : (φ n).gateSize ≤ (n + 2) ^ k :=
      le_trans (φ n).gateSize_le_two_pow_depth
        (le_trans (Nat.pow_le_pow_right (by decide) (hdep n)) (two_pow_clog_sq_bound c₁ c₂ n))
    have hn : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) k
    exact le_trans hg hn
  · exact (Formula.computes_toCircuit_iff).mpr (heval n)

/-- Formula characterization of `BooleanCircuit.InNC1`: a Boolean function family lies in
`BooleanCircuit.InNC1` iff it is computed by a polynomial-size $O(\log n)$-depth De Morgan
formula family. -/
theorem inNC1_iff_formula {L : (n : ℕ) → (Fin n → Bool) → Bool} :
    BooleanCircuit.InNC1 L ↔
      ∃ (c₁ c₂ : ℕ) (φ : ∀ n, Formula (Fin n)),
        (∀ n, (φ n).depth ≤ c₁ * Nat.clog 2 (n + 2) + c₂) ∧
          (∀ n, (φ n).gateSize ≤ (n + 2) ^ c₂) ∧ (∀ n x, (φ n).eval x = L n x) := by
  refine ⟨fun hL ↦ ?_, fun ⟨c₁, c₂, φ, hdep, _, heval⟩ ↦
    inNC1_of_depth_le_clog c₁ c₂ φ hdep heval⟩
  rcases BooleanCircuit.inNC1_iff.mp hL with ⟨cd, _, _, hc⟩
  choose c hc_dep _ hc_comp using hc
  refine ⟨cd, 3 * cd, fun n ↦ (c n).toFormula, fun n ↦ ?_, fun n ↦ ?_, fun n x ↦ ?_⟩
  · rw [Circuit.depth_toFormula]
    have hlog : Nat.clog 2 (max n 1) ≤ Nat.clog 2 (n + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    calc (c n).depth ≤ cd * (Nat.clog 2 (max n 1) + 1) := hc_dep n
      _ ≤ cd * (Nat.clog 2 (n + 2) + 1) :=
        Nat.mul_le_mul_left cd (Nat.add_le_add_right hlog 1)
      _ = cd * Nat.clog 2 (n + 2) + cd := by ring
      _ ≤ cd * Nat.clog 2 (n + 2) + 3 * cd := by omega
  · have hlog : Nat.clog 2 (max n 1) ≤ Nat.clog 2 (n + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    have hdep' : (c n).depth ≤ cd * Nat.clog 2 (n + 2) + cd := by
      calc (c n).depth ≤ cd * (Nat.clog 2 (max n 1) + 1) := hc_dep n
        _ ≤ cd * (Nat.clog 2 (n + 2) + 1) :=
          Nat.mul_le_mul_left cd (Nat.add_le_add_right hlog 1)
        _ = cd * Nat.clog 2 (n + 2) + cd := by ring
    have h2 : 2 ^ (c n).toFormula.depth ≤ (n + 2) ^ (2 * cd + cd) := by
      rw [Circuit.depth_toFormula]
      exact le_trans (Nat.pow_le_pow_right (by decide) hdep') (two_pow_clog_sq_bound cd cd n)
    rw [show 2 * cd + cd = 3 * cd by omega] at h2
    exact le_trans (c n).toFormula.gateSize_le_two_pow_depth h2
  · rw [Circuit.eval_toFormula]; exact hc_comp n x

private lemma add_two_le_pow_add_two (s n c : ℕ) (hs : s ≤ (n + 2) ^ c) :
    s + 2 ≤ (n + 2) ^ (c + 2) := by
  have h1 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow _ _ (by omega)
  have hsq : 3 ≤ (n + 2) ^ 2 := by
    rw [sq]; exact le_trans (by decide : 3 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
  calc s + 2 ≤ (n + 2) ^ c + 2 := Nat.add_le_add_right hs 2
    _ ≤ 3 * (n + 2) ^ c := by omega
    _ ≤ (n + 2) ^ 2 * (n + 2) ^ c := Nat.mul_le_mul_right _ hsq
    _ = (n + 2) ^ (c + 2) := by rw [← pow_add, add_comm 2 c]

/-- `InTC0` is closed under Boolean negation. -/
lemma InTC0.compl {L : (n : ℕ) → (Fin n → Bool) → Bool} (hL : InTC0 L) :
    InTC0 (fun n x ↦ !(L n x)) := by
  rcases hL with ⟨d, c, C, hdep, hsz, heval⟩
  refine ⟨d + 1, c + 2, fun n ↦ (C n).compl, fun n ↦ by simp [hdep n],
    fun n ↦ by rw [ThresholdCircuit.totalSize_compl]; exact add_two_le_pow_add_two _ n c (hsz n),
    fun n x ↦ by simp [heval n x]⟩

/-- `InTC0` is closed under uniform polynomial-fan-in composition of constant-depth circuits. -/
lemma InTC0.compose_fin (m : ℕ → ℕ) (cm : ℕ) (hm : ∀ n, m n ≤ (n + 2) ^ cm)
    (outer : ∀ n, ThresholdCircuit (Fin (m n))) (d₀ c₀ : ℕ)
    (hdo : ∀ n, (outer n).depth ≤ d₀) (hso : ∀ n, (outer n).totalSize ≤ (n + 2) ^ c₀)
    (inner : ∀ n, Fin (m n) → ThresholdCircuit (Fin n)) (d₁ c₁ : ℕ)
    (hdi : ∀ n i, (inner n i).depth ≤ d₁) (hsi : ∀ n i, (inner n i).totalSize ≤ (n + 2) ^ c₁) :
    InTC0 (fun n x ↦ (outer n).eval (fun i ↦ (inner n i).eval x)) := by
  refine ⟨d₀ + d₁, cm + c₁ + c₀ + 1, fun n ↦ (outer n).composeFin (inner n), fun n ↦
    le_trans ((outer n).depth_composeFin_le (inner n))
      (Nat.add_le_add (hdo n) (Finset.sup_le fun i _ ↦ hdi n i)), fun n ↦ ?_, fun n x ↦ by simp⟩
  rw [ThresholdCircuit.totalSize_composeFin]
  have hsum : (∑ i : Fin (m n), (inner n i).totalSize) ≤ (n + 2) ^ (cm + c₁) :=
    calc (∑ i : Fin (m n), (inner n i).totalSize)
      _ ≤ ∑ _ : Fin (m n), (n + 2) ^ c₁ := Finset.sum_le_sum fun i _ ↦ hsi n i
      _ = m n * (n + 2) ^ c₁ := by simp
      _ ≤ (n + 2) ^ cm * (n + 2) ^ c₁ := Nat.mul_le_mul_right _ (hm n)
      _ = (n + 2) ^ (cm + c₁) := by rw [pow_add]
  have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (Nat.le_add_right (cm + c₁) c₀)
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (Nat.le_add_left c₀ (cm + c₁))
  have h3 : (∑ i : Fin (m n), (inner n i).totalSize) + (outer n).totalSize ≤
      2 * (n + 2) ^ (cm + c₁ + c₀) := by have := hso n; omega
  exact le_trans h3 (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))

/-- Any logarithmic-width Boolean table family indexed into inputs lies in `InTC0`. -/
lemma inTC0_lookupTable_comp (k : ℕ → ℕ) (c c₀ : ℕ)
    (hk : ∀ n, k n ≤ c * Nat.clog 2 (n + 2) + c₀)
    (f : ∀ n, (Fin (k n) → Bool) → Bool) (idx : ∀ n, Fin (k n) → Fin n) :
    InTC0 (fun n x ↦ f n (fun i ↦ x (idx n i))) := by
  obtain ⟨C, hC⟩ := exists_poly_totalSize_lookupTableCircuit k c c₀ hk f
  refine ⟨3, C, fun n ↦ (lookupTableCircuit (k n) (f n)).mapInput (idx n), fun n ↦ ?_,
    fun n ↦ ?_, fun n x ↦ by simp [Function.comp_def]⟩
  · rw [ThresholdCircuit.depth_mapInput]; exact depth_lookupTableCircuit_le _ _
  · rw [ThresholdCircuit.totalSize_mapInput]; exact hC n

/-- Canonical $n$-ary Boolean conjunction family `PaperLib.BooleanFunction.andBool` lies in `InTC0`
via a single depth-1 unbounded-fan-in `conj` gate. -/
lemma inTC0_andBool : InTC0 (fun n ↦ PaperLib.BooleanFunction.andBool (ι := Fin n)) := by
  let C : ∀ n, ThresholdCircuit (Fin n) := fun n ↦
    ⟨1, fun _ ↦ .conj ((List.finRange n).map .input), .gate ⟨0, Nat.zero_lt_one⟩⟩
  refine ⟨1, 1, C, fun n ↦ ?_, fun n ↦ ?_, fun n x ↦ ?_⟩
  · change (C n).gateDepth ⟨0, Nat.zero_lt_one⟩ ≤ 1
    rw [ThresholdCircuit.gateDepth_eq]; simp [C, Function.comp_def, foldr_max_replicate_zero]
  · rw [ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]; simp [C]; omega
  · change (C n).gateVal x ⟨0, Nat.zero_lt_one⟩ = PaperLib.BooleanFunction.andBool x
    rw [ThresholdCircuit.gateVal_eq]
    apply Bool.eq_iff_iff.mpr
    simp [C, PaperLib.BooleanFunction.andBool_eq_true_iff, List.all_map, Function.comp_def]

/-- Negative non-vacuity witness: no depth-0 threshold circuit computes
`PaperLib.BooleanFunction.andBool` on `Fin 2`. -/
lemma not_computes_andBool_two_of_depth_eq_zero (C : ThresholdCircuit (Fin 2))
    (hdep : C.depth = 0) : ¬ C.Computes (PaperLib.BooleanFunction.andBool (ι := Fin 2)) := by
  intro hc; cases hout : C.output with
  | const b =>
    cases b
    · have := hc (fun _ ↦ true)
      simp [ThresholdCircuit.eval_def, hout, PaperLib.BooleanFunction.andBool_true] at this
    · have := hc (fun _ ↦ false)
      have hf : PaperLib.BooleanFunction.andBool (fun _ : Fin 2 ↦ false) = false :=
        PaperLib.BooleanFunction.andBool_eq_false_iff.mpr ⟨0, rfl⟩
      simp [ThresholdCircuit.eval_def, hout, hf] at this
  | input i =>
    rcases i with ⟨_ | _ | _, hi⟩
    · have := hc (fun j ↦ j == 0)
      have hf : PaperLib.BooleanFunction.andBool (fun j : Fin 2 ↦ j == 0) = false :=
        PaperLib.BooleanFunction.andBool_eq_false_iff.mpr ⟨1, rfl⟩
      simp [ThresholdCircuit.eval_def, hout, hf] at this
    · have := hc (fun j ↦ j == 1)
      have hf : PaperLib.BooleanFunction.andBool (fun j : Fin 2 ↦ j == 1) = false :=
        PaperLib.BooleanFunction.andBool_eq_false_iff.mpr ⟨0, rfl⟩
      simp [ThresholdCircuit.eval_def, hout, hf] at this
    · omega
  | gate j =>
    have h1 := C.one_le_gateDepth j
    have hdep' : C.gateDepth j = 0 := by simpa [ThresholdCircuit.depth_def, hout] using hdep
    omega

end Computability
