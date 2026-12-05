module

public import PaperLib.Computability.Circuit.Defs.Basic

/-!
# Combinational Depth, Algebraic Circuit Combinators, and Parity Separation

This module develops combinational depth, algebraic circuit combinators, monotone-safe size padding,
and the two-variable parity separation witness on top of straight-line De Morgan circuits:

- Stage-wire and gate combinational depth (`Wire.depthVal`, `Gate.depthVal`, `Gate.one_le_depthVal`)
  and recursive circuit combinational depth (`Circuit.gateDepth`, `Circuit.wireDepth`,
  `Circuit.depth`) with sharp depth-size bounds (`Circuit.one_le_gateDepth`,
  `Circuit.gateDepth_le_val_add_one`, `Circuit.wireDepth_le`, `Circuit.depth_le_size`,
  `Circuit.depth_eq_zero_of_size_eq_zero`).
- Algebraic circuit combinators (`Circuit.const`, `Circuit.var`, `Circuit.compl`, `Circuit.inf`,
  `Circuit.sup`, `Circuit.mapInput`), monotone-preserving size padding (`Circuit.padToSize`) giving
  exact-size realizability (`hasCircuitSize_iff_exists_size_eq`), and the explicit two-variable
  parity circuit (`xorCircuit`) separating positive circuit size from size $0$
  (`not_hasCircuitSize_xor_zero`, `exists_hasCircuitSize_and_not_hasCircuitSize`).

## Main declarations

- `BooleanCircuit.Wire.depthVal`, `BooleanCircuit.Gate.depthVal`,
  `BooleanCircuit.Gate.one_le_depthVal`: stage-wire and gate combinational depth.
- `BooleanCircuit.Circuit.gateDepth`, `BooleanCircuit.Circuit.wireDepth`,
  `BooleanCircuit.Circuit.depth`, `BooleanCircuit.Circuit.depth_le_size`,
  `BooleanCircuit.Circuit.depth_eq_zero_of_size_eq_zero`: combinational gate, wire, and circuit
  depth and sharp depth-size bounds.
- `BooleanCircuit.Circuit.const`, `BooleanCircuit.Circuit.var`, `BooleanCircuit.Circuit.compl`,
  `BooleanCircuit.Circuit.inf`, `BooleanCircuit.Circuit.sup`, `BooleanCircuit.Circuit.mapInput`,
  `BooleanCircuit.Circuit.padToSize`, `BooleanCircuit.hasCircuitSize_iff_exists_size_eq`:
  algebraic combinators and monotone-safe dummy-gate padding.
- `BooleanCircuit.xorCircuit`, `BooleanCircuit.not_hasCircuitSize_xor_zero`,
  `BooleanCircuit.exists_hasCircuitSize_and_not_hasCircuitSize`: explicit two-variable parity
  witness separating positive circuit size from size $0$.
-/

@[expose] public section

namespace BooleanCircuit

/-! ### Stage Wire and Gate Depth -/

namespace Wire

section Depth

variable {α β : Type*} {k m : ℕ}

/-- Combinational depth of a stage-$k$ wire given prior gate depths
$\mathrm{prev} : \mathrm{Fin}\, k \to \mathbb{N}$: constants and inputs have depth $0$, while gate
wire $j$ inherits $\mathrm{prev}(j)$. -/
def depthVal (prev : Fin k → ℕ) : Wire α k → ℕ
  | .const _ => 0 | .input _ => 0 | .gate j => prev j

/-- Definitional unfolding of `Wire.depthVal`. -/
lemma depthVal_def (prev : Fin k → ℕ) (w : Wire α k) :
    w.depthVal prev = match w with | .const _ => 0 | .input _ => 0 | .gate j => prev j := rfl

/-- Constant wires have combinational depth $0$. -/
@[simp, grind =] lemma depthVal_const (prev : Fin k → ℕ) (b : Bool) :
    (Wire.const b : Wire α k).depthVal prev = 0 := rfl

/-- Input variable wires have combinational depth $0$. -/
@[simp, grind =] lemma depthVal_input (prev : Fin k → ℕ) (x : α) :
    (Wire.input x : Wire α k).depthVal prev = 0 := rfl

/-- Internal gate wire `.gate j` has combinational depth `prev j`. -/
@[simp, grind =] lemma depthVal_gate (prev : Fin k → ℕ) (j : Fin k) :
    (Wire.gate j : Wire α k).depthVal prev = prev j := rfl

/-- Depth of a stage-cast wire `w.castLE h` pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma depthVal_castLE (h : k ≤ m) (prev : Fin m → ℕ) (w : Wire α k) :
    (w.castLE h).depthVal prev = w.depthVal (fun j ↦ prev (j.castLE h)) := by cases w <;> simp

/-- Depth of a shifted wire `w.shiftGates s` pulls back `prev` by adding $s$ to gate indices. -/
@[simp, grind =] lemma depthVal_shiftGates (s : ℕ) (prev : Fin (s + k) → ℕ) (w : Wire α k) :
    (w.shiftGates s).depthVal prev = w.depthVal (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases w <;> simp

/-- Relabeling input variables leaves `Wire.depthVal` unchanged. -/
@[simp, grind =] lemma depthVal_mapInput (f : α → β) (prev : Fin k → ℕ) (w : Wire α k) :
    (w.mapInput f).depthVal prev = w.depthVal prev := by cases w <;> simp

end Depth

end Wire

namespace Gate

section Depth

variable {α β : Type*} {k m : ℕ}

/-- Combinational depth of a stage-$k$ gate given prior gate depths
$\mathrm{prev} : \mathrm{Fin}\, k \to \mathbb{N}$: one plus the maximum depth of its input wires. -/
def depthVal (prev : Fin k → ℕ) : Gate α k → ℕ
  | .compl w => w.depthVal prev + 1
  | .inf w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1
  | .sup w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1

/-- Definitional unfolding of `Gate.depthVal`. -/
lemma depthVal_def (prev : Fin k → ℕ) (g : Gate α k) :
    g.depthVal prev =
      match g with
      | .compl w => w.depthVal prev + 1
      | .inf w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1
      | .sup w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1 := rfl

/-- Combinational depth of a complement gate is one plus its operand wire depth. -/
@[simp, grind =] lemma depthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (Gate.compl w).depthVal prev = w.depthVal prev + 1 := rfl

/-- Combinational depth of a meet gate is one plus the maximum depth of its operand wires. -/
@[simp, grind =] lemma depthVal_inf (prev : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.inf w₁ w₂).depthVal prev = max (w₁.depthVal prev) (w₂.depthVal prev) + 1 := rfl

/-- Combinational depth of a join gate is one plus the maximum depth of its operand wires. -/
@[simp, grind =] lemma depthVal_sup (prev : Fin k → ℕ) (w₁ w₂ : Wire α k) :
    (Gate.sup w₁ w₂).depthVal prev = max (w₁.depthVal prev) (w₂.depthVal prev) + 1 := rfl

/-- Depth of a stage-cast gate `g.castLE h` pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma depthVal_castLE (h : k ≤ m) (prev : Fin m → ℕ) (g : Gate α k) :
    (g.castLE h).depthVal prev = g.depthVal (fun j ↦ prev (j.castLE h)) := by cases g <;> simp

/-- Depth of a shifted gate `g.shiftGates s` pulls back `prev` by adding $s$ to gate indices. -/
@[simp, grind =] lemma depthVal_shiftGates (s : ℕ) (prev : Fin (s + k) → ℕ) (g : Gate α k) :
    (g.shiftGates s).depthVal prev = g.depthVal (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases g <;> simp

/-- Relabeling input variables leaves `Gate.depthVal` unchanged. -/
@[simp, grind =] lemma depthVal_mapInput (f : α → β) (prev : Fin k → ℕ) (g : Gate α k) :
    (g.mapInput f).depthVal prev = g.depthVal prev := by cases g <;> simp

/-- Every gate contributes at least $1$ to combinational depth. -/
lemma one_le_depthVal (prev : Fin k → ℕ) (g : Gate α k) : 1 ≤ g.depthVal prev := by cases g <;> simp

end Depth

end Gate

/-! ### Combinational Depth -/

namespace Circuit

section Depth

variable {α : Type*}

/-- Combinational depth of gate $k \in \mathrm{Fin}\, C.\mathrm{size}$ in circuit $C$: the longest
directed gate path ending at gate $k$. -/
def gateDepth (C : Circuit α) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `Circuit.gateDepth` in terms of `Gate.depthVal`. -/
lemma gateDepth_eq (C : Circuit α) (k : Fin C.size) :
    C.gateDepth k =
      (C.gates k).depthVal
        (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateDepth]

/-- Prefix-agreement invariance of `Circuit.gateDepth`: if two circuits share the first $m$ gates,
their gate depths agree for all $k < m$. -/
lemma gateDepth_congr_prefix {C₁ C₂ : Circuit α} {m : ℕ}
    (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (k : ℕ) (hk : k < m) :
    C₁.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [gateDepth_eq, gateDepth_eq, hg n hk]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Combinational depth of a stage-$k$ wire $w$ ($k \le C.\mathrm{size}$) in circuit $C$. -/
def wireDepth (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional unfolding of `Circuit.wireDepth`. -/
lemma wireDepth_def (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireDepth hk w =
      w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := rfl

/-- Constant wires have combinational depth $0$ inside any circuit. -/
@[simp, grind =] lemma wireDepth_const (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (b : Bool) :
    C.wireDepth hk (.const b) = 0 := rfl

/-- Input wires have combinational depth $0$ inside any circuit. -/
@[simp, grind =] lemma wireDepth_input (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (x : α) :
    C.wireDepth hk (.input x) = 0 := rfl

/-- Internal gate wire `.gate j` has combinational depth `C.gateDepth`. -/
@[simp, grind =] lemma wireDepth_gate (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (j : Fin k) :
    C.wireDepth hk (.gate j) = C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Stage inclusion `Wire.castLE` preserves circuit wire depth. -/
@[simp, grind =] lemma wireDepth_castLE (C : Circuit α) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ C.size)
    (w : Wire α k) :
    C.wireDepth hm (w.castLE hkm) = C.wireDepth (le_trans hkm hm) w := by simp [wireDepth]

/-- Combinational depth of circuit $C$, defined as the combinational depth of `C.output`. -/
def depth (C : Circuit α) : ℕ := C.wireDepth le_rfl C.output

/-- Definitional unfolding of `Circuit.depth` in terms of `Circuit.wireDepth`. -/
lemma depth_def (C : Circuit α) : C.depth = C.wireDepth le_rfl C.output := rfl

/-- Every internal gate of $C$ has combinational depth at least $1$. -/
lemma one_le_gateDepth (C : Circuit α) (k : Fin C.size) : 1 ≤ C.gateDepth k := by
  rw [gateDepth_eq]; exact Gate.one_le_depthVal _ _

/-- Gate $k$ in a topologically ordered circuit has depth at most $k + 1$. -/
lemma gateDepth_le_val_add_one (C : Circuit α) (k : Fin C.size) :
    C.gateDepth k ≤ k.val + 1 := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    have hwire : ∀ w : Wire α k.val,
        w.depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) ≤
          k.val := by
      intro w; cases w with
      | const _ => exact Nat.zero_le _
      | input _ => exact Nat.zero_le _
      | gate j =>
        simp only [Wire.depthVal_gate]
        have hj := ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl; omega
    rw [gateDepth_eq]
    cases C.gates k with
    | compl w => exact Nat.add_le_add_right (hwire w) 1
    | inf w₁ w₂ => exact Nat.add_le_add_right (max_le (hwire w₁) (hwire w₂)) 1
    | sup w₁ w₂ => exact Nat.add_le_add_right (max_le (hwire w₁) (hwire w₂)) 1

/-- Any stage-$k$ wire in $C$ has combinational depth at most $k$. -/
lemma wireDepth_le (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireDepth hk w ≤ k := by
  cases w with
  | const _ => simp
  | input _ => simp
  | gate j =>
    rw [wireDepth_gate]
    exact le_trans (C.gateDepth_le_val_add_one ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) j.isLt

/-- The combinational depth of any straight-line circuit never exceeds its gate size. -/
lemma depth_le_size (C : Circuit α) : C.depth ≤ C.size := C.wireDepth_le le_rfl C.output

/-- Every circuit of gate size $0$ has combinational depth $0$. -/
lemma depth_eq_zero_of_size_eq_zero {C : Circuit α} (h : C.size = 0) : C.depth = 0 := by
  have hle := C.depth_le_size; omega

end Depth

/-! ### Algebraic Circuit Combinators and Monotone-Safe Padding -/

section Combinators

variable {α β B : Type*}

/-- Constant circuit of size $0$ and depth $0$ outputting Boolean constant $b \in \mathrm{Bool}$. -/
def const (b : Bool) : Circuit α := ⟨0, fun k ↦ Fin.elim0 k, .const b⟩

/-- Definitional unfolding of `Circuit.const`. -/
lemma const_def (b : Bool) :
    (Circuit.const b : Circuit α) = ⟨0, fun k ↦ Fin.elim0 k, .const b⟩ := rfl

/-- `Circuit.const b` has gate size $0$. -/
@[simp, grind =] lemma size_const (b : Bool) : (Circuit.const b : Circuit α).size = 0 := rfl

/-- `Circuit.const b` has vacuous gate map `Fin.elim0`. -/
@[simp] lemma gates_const (b : Bool) (k : Fin (Circuit.const b : Circuit α).size) :
    (Circuit.const b : Circuit α).gates k = Fin.elim0 k := Fin.elim0 k

/-- Output wire of `Circuit.const b` is `.const b`. -/
@[simp, grind =] lemma output_const (b : Bool) :
    (Circuit.const b : Circuit α).output = .const b := rfl

/-- `Circuit.const b` has combinational depth $0$. -/
@[simp, grind =] lemma depth_const (b : Bool) : (Circuit.const b : Circuit α).depth = 0 := rfl

/-- `Circuit.const b` evaluates to $\top$ for `true` and $\bot$ for `false`. -/
@[simp, grind =] lemma eval_const [BooleanAlgebra B] (b : Bool) (v : α → B) :
    (Circuit.const b : Circuit α).eval v = (if b then ⊤ else ⊥) := by cases b <;> rfl

/-- Over `Bool`, `Circuit.const b` evaluates directly to `b`. -/
@[grind =] lemma eval_const_bool (b : Bool) (v : α → Bool) :
    (Circuit.const b : Circuit α).eval v = b := by cases b <;> rfl

/-- Projection circuit of size $0$ and depth $0$ outputting input variable $x \in \alpha$. -/
def var (x : α) : Circuit α := ⟨0, fun k ↦ Fin.elim0 k, .input x⟩

/-- Definitional unfolding of `Circuit.var`. -/
lemma var_def (x : α) : Circuit.var x = ⟨0, fun k ↦ Fin.elim0 k, .input x⟩ := rfl

/-- `Circuit.var x` has gate size $0$. -/
@[simp, grind =] lemma size_var (x : α) : (Circuit.var x).size = 0 := rfl

/-- `Circuit.var x` has vacuous gate map `Fin.elim0`. -/
@[simp] lemma gates_var (x : α) (k : Fin (Circuit.var x).size) :
    (Circuit.var x).gates k = Fin.elim0 k := Fin.elim0 k

/-- Output wire of `Circuit.var x` is `.input x`. -/
@[simp, grind =] lemma output_var (x : α) : (Circuit.var x).output = .input x := rfl

/-- `Circuit.var x` has combinational depth $0$. -/
@[simp, grind =] lemma depth_var (x : α) : (Circuit.var x).depth = 0 := rfl

/-- `Circuit.var x` evaluates to `v x`. -/
@[simp, grind =] lemma eval_var [BooleanAlgebra B] (x : α) (v : α → B) :
    (Circuit.var x).eval v = v x := rfl

/-- Unary complement combinator appending one final `Gate.compl` gate negating `C.output`. -/
def compl (C : Circuit α) : Circuit α where
  size := C.size + 1
  gates k :=
    if hk : k.val < C.size then C.gates ⟨k.val, hk⟩ else .compl (C.output.castLE (Nat.not_lt.mp hk))
  output := .gate (Fin.last C.size)

/-- `C.compl` has gate size `C.size + 1`. -/
@[simp, grind =] lemma size_compl (C : Circuit α) : C.compl.size = C.size + 1 := rfl

/-- Output wire of `C.compl` is the appended gate `Fin.last C.size`. -/
@[simp, grind =] lemma output_compl (C : Circuit α) :
    C.compl.output = .gate (Fin.last C.size) := rfl

/-- On any gate index $k < C.\mathrm{size}$, `C.compl.gates k` equals `C.gates ⟨k.val, hk⟩`. -/
lemma gates_compl_lt (C : Circuit α) (k : Fin C.compl.size) (hk : k.val < C.size) :
    C.compl.gates k = C.gates ⟨k.val, hk⟩ := by
  simp only [Circuit.compl, hk, ↓reduceDIte]

/-- On indices `k.castSucc` ($k < C.\mathrm{size}$), `C.compl` retains `C.gates k`. -/
@[simp, grind =] lemma gates_compl_castSucc (C : Circuit α) (k : Fin C.size) :
    C.compl.gates k.castSucc = C.gates k :=
  C.gates_compl_lt k.castSucc k.isLt

/-- On the final gate index $k \ge C.\mathrm{size}$, `C.compl.gates k` negates `C.output`. -/
lemma gates_compl_ge (C : Circuit α) (k : Fin C.compl.size) (hk : C.size ≤ k.val) :
    C.compl.gates k = .compl (C.output.castLE hk) := by
  have hnot : ¬ k.val < C.size := by omega
  simp only [Circuit.compl, hnot, ↓reduceDIte]

/-- The final gate of `C.compl` is `Gate.compl C.output`. -/
@[simp, grind =] lemma gates_compl_last (C : Circuit α) :
    C.compl.gates (Fin.last C.size) = .compl C.output := by
  simp only [Circuit.compl, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Wire.castLE_rfl]

/-- `C.compl` evaluates to `(C.eval v)ᶜ`. -/
@[simp, grind =] lemma eval_compl [BooleanAlgebra B] (C : Circuit α) (v : α → B) :
    C.compl.eval v = (C.eval v)ᶜ := by
  have hlast : C.compl.eval v =
      C.compl.gateVal v ⟨C.size, by simp only [size_compl]; omega⟩ := rfl
  rw [hlast, gateVal_eq, C.gates_compl_ge _ le_rfl]
  simp only [Wire.castLE_rfl, Gate.evalVal_compl, eval_def, wireVal_def]
  congr 2; ext j
  exact gateVal_congr_prefix (by simp only [size_compl]; omega : C.size ≤ C.compl.size) le_rfl
    (fun i hi ↦ C.gates_compl_lt ⟨i, by simp only [size_compl]; omega⟩ hi) v j.val j.isLt

/-- `C.compl` increments combinational depth by $1$. -/
@[simp, grind =] lemma depth_compl (C : Circuit α) : C.compl.depth = C.depth + 1 := by
  have hlast : C.compl.depth =
      C.compl.gateDepth ⟨C.size, by simp only [size_compl]; omega⟩ := rfl
  rw [hlast, gateDepth_eq, C.gates_compl_ge _ le_rfl]
  simp only [Wire.castLE_rfl, Gate.depthVal_compl, depth_def, wireDepth_def]
  congr 2; ext j
  exact gateDepth_congr_prefix (by simp only [size_compl]; omega : C.size ≤ C.compl.size) le_rfl
    (fun i hi ↦ C.gates_compl_lt ⟨i, by simp only [size_compl]; omega⟩ hi) j.val j.isLt

/-- Binary conjunction / meet combinator concatenating $C_1$, $C_1.\mathrm{size}$-shifted $C_2$,
and one terminal `Gate.inf` gate combining their outputs. -/
def inf (C₁ C₂ : Circuit α) : Circuit α where
  size := C₁.size + C₂.size + 1
  gates k :=
    if h₁ : k.val < C₁.size then C₁.gates ⟨k.val, h₁⟩
    else if h₂ : k.val < C₁.size + C₂.size then
      ((C₂.gates ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
        (Nat.add_sub_of_le (Nat.not_lt.mp h₁)).le
    else .inf (C₁.output.castLE (by omega)) ((C₂.output.shiftGates C₁.size).castLE (by omega))
  output := .gate (Fin.last (C₁.size + C₂.size))

/-- `C₁.inf C₂` has gate size `C₁.size + C₂.size + 1`. -/
@[simp, grind =] lemma size_inf (C₁ C₂ : Circuit α) :
    (C₁.inf C₂).size = C₁.size + C₂.size + 1 := rfl

/-- Output wire of `C₁.inf C₂` is the terminal gate `Fin.last (C₁.size + C₂.size)`. -/
@[simp, grind =] lemma output_inf (C₁ C₂ : Circuit α) :
    (C₁.inf C₂).output = .gate (Fin.last (C₁.size + C₂.size)) := rfl

/-- On $k < C_1.\mathrm{size}$, `(C₁.inf C₂).gates k` equals `C₁.gates ⟨k.val, hk⟩`. -/
lemma gates_inf_lt_left (C₁ C₂ : Circuit α) (k : Fin (C₁.inf C₂).size) (hk : k.val < C₁.size) :
    (C₁.inf C₂).gates k = C₁.gates ⟨k.val, hk⟩ := by
  simp only [Circuit.inf, hk, ↓reduceDIte]

/-- On the shifted right block $C_1.\mathrm{size} \le k < C_1.\mathrm{size} + C_2.\mathrm{size}$,
`(C₁.inf C₂).gates k` equals the shifted gate of $C_2$ at index $k - C_1.\mathrm{size}$. -/
lemma gates_inf_lt_right (C₁ C₂ : Circuit α) (k : Fin (C₁.inf C₂).size)
    (hge : C₁.size ≤ k.val) (hlt : k.val < C₁.size + C₂.size) :
    (C₁.inf C₂).gates k =
      ((C₂.gates ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
        (Nat.add_sub_of_le hge).le := by
  have hnot : ¬ k.val < C₁.size := by omega
  simp only [Circuit.inf, hnot, hlt, ↓reduceDIte]

/-- On the terminal gate index $k \ge C_1.\mathrm{size} + C_2.\mathrm{size}$,
`(C₁.inf C₂).gates k` combines the cast and shifted outputs via `Gate.inf`. -/
lemma gates_inf_ge (C₁ C₂ : Circuit α) (k : Fin (C₁.inf C₂).size)
    (hk : C₁.size + C₂.size ≤ k.val) :
    (C₁.inf C₂).gates k =
      .inf (C₁.output.castLE (le_trans (Nat.le_add_right C₁.size C₂.size) hk))
        ((C₂.output.shiftGates C₁.size).castLE hk) := by
  have h₁ : ¬ k.val < C₁.size := by omega
  have h₂ : ¬ k.val < C₁.size + C₂.size := by omega
  simp only [Circuit.inf, h₁, h₂, ↓reduceDIte]

/-- The terminal gate of `C₁.inf C₂` is `Gate.inf` on the cast and shifted outputs. -/
@[simp, grind =] lemma gates_inf_last (C₁ C₂ : Circuit α) :
    (C₁.inf C₂).gates (Fin.last (C₁.size + C₂.size)) =
      .inf (C₁.output.castLE (Nat.le_add_right C₁.size C₂.size))
        (C₂.output.shiftGates C₁.size) := by
  have hnot : ¬ C₁.size + C₂.size < C₁.size := by omega
  simp only [Circuit.inf, Fin.val_last, hnot, lt_self_iff_false, ↓reduceDIte, Wire.castLE_rfl]

private lemma gateVal_inf_left [BooleanAlgebra B] (C₁ C₂ : Circuit α) (v : α → B)
    (i : Fin C₁.size) :
    (C₁.inf C₂).gateVal v ⟨i.val, by simp only [size_inf]; omega⟩ = C₁.gateVal v i :=
  gateVal_congr_prefix (by simp only [size_inf]; omega : C₁.size ≤ (C₁.inf C₂).size) le_rfl
    (fun m hm ↦ gates_inf_lt_left C₁ C₂ ⟨m, by simp only [size_inf]; omega⟩ hm) v i.val i.isLt

private lemma gates_inf_add (C₁ C₂ : Circuit α) (m : ℕ) (hm : m < C₂.size) :
    (C₁.inf C₂).gates ⟨C₁.size + m, by simp only [size_inf]; omega⟩ =
      (C₂.gates ⟨m, hm⟩).shiftGates C₁.size := by
  have h₁ : ¬ C₁.size + m < C₁.size := by omega
  have h₂ : C₁.size + m < C₁.size + C₂.size := by omega
  simp only [Circuit.inf, h₁, h₂, ↓reduceDIte]
  generalize_proofs hp₁ hp₂
  revert hp₁ hp₂
  rw [Nat.add_sub_cancel_left]
  intro _ _
  exact Gate.castLE_rfl _

private lemma gateVal_inf_right [BooleanAlgebra B] (C₁ C₂ : Circuit α) (v : α → B)
    (i : Fin C₂.size) :
    (C₁.inf C₂).gateVal v ⟨C₁.size + i.val, by simp only [size_inf]; omega⟩ = C₂.gateVal v i := by
  obtain ⟨n, hn⟩ := i
  dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateVal_eq, gateVal_eq, gates_inf_add C₁ C₂ m hn, Gate.evalVal_shiftGates]
    congr 1; ext j
    exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)

/-- `C₁.inf C₂` evaluates to `C₁.eval v ⊓ C₂.eval v`. -/
@[simp, grind =] lemma eval_inf [BooleanAlgebra B] (C₁ C₂ : Circuit α) (v : α → B) :
    (C₁.inf C₂).eval v = C₁.eval v ⊓ C₂.eval v := by
  have hlast : (C₁.inf C₂).eval v =
      (C₁.inf C₂).gateVal v ⟨C₁.size + C₂.size, by simp only [size_inf]; omega⟩ := rfl
  rw [hlast, gateVal_eq, gates_inf_ge C₁ C₂ _ le_rfl]
  simp only [Wire.castLE_rfl, Gate.evalVal_inf, Wire.evalVal_castLE, Wire.evalVal_shiftGates,
    eval_def, wireVal_def]
  congr 1
  · congr 1; ext j; exact gateVal_inf_left C₁ C₂ v j
  · congr 1; ext j; exact gateVal_inf_right C₁ C₂ v j

private lemma gateDepth_inf_left (C₁ C₂ : Circuit α) (i : Fin C₁.size) :
    (C₁.inf C₂).gateDepth ⟨i.val, by simp only [size_inf]; omega⟩ = C₁.gateDepth i :=
  gateDepth_congr_prefix (by simp only [size_inf]; omega : C₁.size ≤ (C₁.inf C₂).size) le_rfl
    (fun m hm ↦ gates_inf_lt_left C₁ C₂ ⟨m, by simp only [size_inf]; omega⟩ hm) i.val i.isLt

private lemma gateDepth_inf_right (C₁ C₂ : Circuit α) (i : Fin C₂.size) :
    (C₁.inf C₂).gateDepth ⟨C₁.size + i.val, by simp only [size_inf]; omega⟩ = C₂.gateDepth i := by
  obtain ⟨n, hn⟩ := i
  dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateDepth_eq, gateDepth_eq, gates_inf_add C₁ C₂ m hn, Gate.depthVal_shiftGates]
    congr 1; ext j
    exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)

/-- `C₁.inf C₂` has combinational depth `max C₁.depth C₂.depth + 1`. -/
@[simp, grind =] lemma depth_inf (C₁ C₂ : Circuit α) :
    (C₁.inf C₂).depth = max C₁.depth C₂.depth + 1 := by
  have hlast : (C₁.inf C₂).depth =
      (C₁.inf C₂).gateDepth ⟨C₁.size + C₂.size, by simp only [size_inf]; omega⟩ := rfl
  rw [hlast, gateDepth_eq, gates_inf_ge C₁ C₂ _ le_rfl]
  simp only [Wire.castLE_rfl, Gate.depthVal_inf, Wire.depthVal_castLE, Wire.depthVal_shiftGates,
    depth_def, wireDepth_def]
  congr 1; congr 1
  · congr 1; ext j; exact gateDepth_inf_left C₁ C₂ j
  · congr 1; ext j; exact gateDepth_inf_right C₁ C₂ j

/-- Binary disjunction / join combinator concatenating $C_1$, $C_1.\mathrm{size}$-shifted $C_2$,
and one terminal `Gate.sup` gate combining their outputs. -/
def sup (C₁ C₂ : Circuit α) : Circuit α where
  size := C₁.size + C₂.size + 1
  gates k :=
    if h₁ : k.val < C₁.size then C₁.gates ⟨k.val, h₁⟩
    else if h₂ : k.val < C₁.size + C₂.size then
      ((C₂.gates ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
        (Nat.add_sub_of_le (Nat.not_lt.mp h₁)).le
    else .sup (C₁.output.castLE (by omega)) ((C₂.output.shiftGates C₁.size).castLE (by omega))
  output := .gate (Fin.last (C₁.size + C₂.size))

/-- `C₁.sup C₂` has gate size `C₁.size + C₂.size + 1`. -/
@[simp, grind =] lemma size_sup (C₁ C₂ : Circuit α) :
    (C₁.sup C₂).size = C₁.size + C₂.size + 1 := rfl

/-- Output wire of `C₁.sup C₂` is the terminal gate `Fin.last (C₁.size + C₂.size)`. -/
@[simp, grind =] lemma output_sup (C₁ C₂ : Circuit α) :
    (C₁.sup C₂).output = .gate (Fin.last (C₁.size + C₂.size)) := rfl

/-- On $k < C_1.\mathrm{size}$, `(C₁.sup C₂).gates k` equals `C₁.gates ⟨k.val, hk⟩`. -/
lemma gates_sup_lt_left (C₁ C₂ : Circuit α) (k : Fin (C₁.sup C₂).size) (hk : k.val < C₁.size) :
    (C₁.sup C₂).gates k = C₁.gates ⟨k.val, hk⟩ := by
  simp only [Circuit.sup, hk, ↓reduceDIte]

/-- On the shifted right block $C_1.\mathrm{size} \le k < C_1.\mathrm{size} + C_2.\mathrm{size}$,
`(C₁.sup C₂).gates k` equals the shifted gate of $C_2$ at index $k - C_1.\mathrm{size}$. -/
lemma gates_sup_lt_right (C₁ C₂ : Circuit α) (k : Fin (C₁.sup C₂).size)
    (hge : C₁.size ≤ k.val) (hlt : k.val < C₁.size + C₂.size) :
    (C₁.sup C₂).gates k =
      ((C₂.gates ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
        (Nat.add_sub_of_le hge).le := by
  have hnot : ¬ k.val < C₁.size := by omega
  simp only [Circuit.sup, hnot, hlt, ↓reduceDIte]

/-- On the terminal gate index $k \ge C_1.\mathrm{size} + C_2.\mathrm{size}$,
`(C₁.sup C₂).gates k` combines the cast and shifted outputs via `Gate.sup`. -/
lemma gates_sup_ge (C₁ C₂ : Circuit α) (k : Fin (C₁.sup C₂).size)
    (hk : C₁.size + C₂.size ≤ k.val) :
    (C₁.sup C₂).gates k =
      .sup (C₁.output.castLE (le_trans (Nat.le_add_right C₁.size C₂.size) hk))
        ((C₂.output.shiftGates C₁.size).castLE hk) := by
  have h₁ : ¬ k.val < C₁.size := by omega
  have h₂ : ¬ k.val < C₁.size + C₂.size := by omega
  simp only [Circuit.sup, h₁, h₂, ↓reduceDIte]

/-- The terminal gate of `C₁.sup C₂` is `Gate.sup` on the cast and shifted outputs. -/
@[simp, grind =] lemma gates_sup_last (C₁ C₂ : Circuit α) :
    (C₁.sup C₂).gates (Fin.last (C₁.size + C₂.size)) =
      .sup (C₁.output.castLE (Nat.le_add_right C₁.size C₂.size))
        (C₂.output.shiftGates C₁.size) := by
  have hnot : ¬ C₁.size + C₂.size < C₁.size := by omega
  simp only [Circuit.sup, Fin.val_last, hnot, lt_self_iff_false, ↓reduceDIte, Wire.castLE_rfl]

private lemma sup_gates_eq_inf_gates (C₁ C₂ : Circuit α) (i : ℕ) (hi : i < C₁.size + C₂.size) :
    (C₁.sup C₂).gates ⟨i, by simp only [size_sup]; omega⟩ =
      (C₁.inf C₂).gates ⟨i, by simp only [size_inf]; omega⟩ := by
  by_cases h₁ : i < C₁.size
  · rw [gates_sup_lt_left C₁ C₂ ⟨i, by simp only [size_sup]; omega⟩ h₁,
      gates_inf_lt_left C₁ C₂ ⟨i, by simp only [size_inf]; omega⟩ h₁]
  · have hge : C₁.size ≤ i := Nat.not_lt.mp h₁
    rw [gates_sup_lt_right C₁ C₂ ⟨i, by simp only [size_sup]; omega⟩ hge hi,
      gates_inf_lt_right C₁ C₂ ⟨i, by simp only [size_inf]; omega⟩ hge hi]

private lemma gateVal_sup_prefix_eq_inf [BooleanAlgebra B] (C₁ C₂ : Circuit α) (v : α → B)
    (m : ℕ) (hm : m < C₁.size + C₂.size) :
    (C₁.sup C₂).gateVal v ⟨m, by simp only [size_sup]; omega⟩ =
      (C₁.inf C₂).gateVal v ⟨m, by simp only [size_inf]; omega⟩ :=
  gateVal_congr_prefix
    (by simp only [size_sup]; omega : C₁.size + C₂.size ≤ (C₁.sup C₂).size)
    (by simp only [size_inf]; omega : C₁.size + C₂.size ≤ (C₁.inf C₂).size)
    (sup_gates_eq_inf_gates C₁ C₂) v m hm

private lemma gateDepth_sup_prefix_eq_inf (C₁ C₂ : Circuit α) (m : ℕ)
    (hm : m < C₁.size + C₂.size) :
    (C₁.sup C₂).gateDepth ⟨m, by simp only [size_sup]; omega⟩ =
      (C₁.inf C₂).gateDepth ⟨m, by simp only [size_inf]; omega⟩ :=
  gateDepth_congr_prefix
    (by simp only [size_sup]; omega : C₁.size + C₂.size ≤ (C₁.sup C₂).size)
    (by simp only [size_inf]; omega : C₁.size + C₂.size ≤ (C₁.inf C₂).size)
    (sup_gates_eq_inf_gates C₁ C₂) m hm

/-- `C₁.sup C₂` evaluates to `C₁.eval v ⊔ C₂.eval v`. -/
@[simp, grind =] lemma eval_sup [BooleanAlgebra B] (C₁ C₂ : Circuit α) (v : α → B) :
    (C₁.sup C₂).eval v = C₁.eval v ⊔ C₂.eval v := by
  have hlast : (C₁.sup C₂).eval v =
      (C₁.sup C₂).gateVal v ⟨C₁.size + C₂.size, by simp only [size_sup]; omega⟩ := rfl
  rw [hlast, gateVal_eq, gates_sup_ge C₁ C₂ _ le_rfl]
  simp only [Wire.castLE_rfl, Gate.evalVal_sup, Wire.evalVal_castLE, Wire.evalVal_shiftGates,
    eval_def, wireVal_def]
  congr 1
  · congr 1; ext j
    exact (gateVal_sup_prefix_eq_inf C₁ C₂ v j.val (by omega)).trans (gateVal_inf_left C₁ C₂ v j)
  · congr 1; ext j
    exact (gateVal_sup_prefix_eq_inf C₁ C₂ v (C₁.size + j.val) (by omega)).trans
      (gateVal_inf_right C₁ C₂ v j)

/-- `C₁.sup C₂` has combinational depth `max C₁.depth C₂.depth + 1`. -/
@[simp, grind =] lemma depth_sup (C₁ C₂ : Circuit α) :
    (C₁.sup C₂).depth = max C₁.depth C₂.depth + 1 := by
  have hlast : (C₁.sup C₂).depth =
      (C₁.sup C₂).gateDepth ⟨C₁.size + C₂.size, by simp only [size_sup]; omega⟩ := rfl
  rw [hlast, gateDepth_eq, gates_sup_ge C₁ C₂ _ le_rfl]
  simp only [Wire.castLE_rfl, Gate.depthVal_sup, Wire.depthVal_castLE, Wire.depthVal_shiftGates,
    depth_def, wireDepth_def]
  congr 1; congr 1
  · congr 1; ext j
    exact (gateDepth_sup_prefix_eq_inf C₁ C₂ j.val (by omega)).trans (gateDepth_inf_left C₁ C₂ j)
  · congr 1; ext j
    exact (gateDepth_sup_prefix_eq_inf C₁ C₂ (C₁.size + j.val) (by omega)).trans
      (gateDepth_inf_right C₁ C₂ j)

/-- Relabels input variables along $f : \alpha \to \beta$ throughout a circuit $C$. -/
def mapInput (f : α → β) (C : Circuit α) : Circuit β :=
  ⟨C.size, fun k ↦ (C.gates k).mapInput f, C.output.mapInput f⟩

/-- Definitional unfolding of `Circuit.mapInput`. -/
lemma mapInput_def (f : α → β) (C : Circuit α) :
    C.mapInput f = ⟨C.size, fun k ↦ (C.gates k).mapInput f, C.output.mapInput f⟩ := rfl

/-- `Circuit.mapInput` preserves gate size. -/
@[simp, grind =] lemma size_mapInput (f : α → β) (C : Circuit α) :
    (C.mapInput f).size = C.size := rfl

/-- Internal gates of `C.mapInput f` are the relabeled gates of $C$. -/
@[simp, grind =] lemma gates_mapInput (f : α → β) (C : Circuit α)
    (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gates k = (C.gates (k.cast (size_mapInput f C))).mapInput f := rfl

/-- Output wire of `C.mapInput f` is `C.output.mapInput f`. -/
@[simp, grind =] lemma output_mapInput (f : α → β) (C : Circuit α) :
    (C.mapInput f).output = C.output.mapInput f := rfl

/-- Internal gate evaluation of `C.mapInput f` at $v$ equals that of $C$ at $v \circ f$. -/
@[simp, grind =] lemma gateVal_mapInput [BooleanAlgebra B] (f : α → β) (C : Circuit α) (v : β → B)
    (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gateVal v k = C.gateVal (v ∘ f) (k.cast (size_mapInput f C)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateVal_eq, gateVal_eq, gates_mapInput]
    dsimp only [Fin.val_cast]
    rw [Gate.evalVal_mapInput]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- `(C.mapInput f).eval v` equals `C.eval (v ∘ f)`. -/
@[simp, grind =] lemma eval_mapInput [BooleanAlgebra B] (f : α → β) (C : Circuit α) (v : β → B) :
    (C.mapInput f).eval v = C.eval (v ∘ f) := by
  rw [eval_def, eval_def, wireVal_def, wireVal_def]
  dsimp only [mapInput]
  rw [Wire.evalVal_mapInput]
  congr 1; ext j
  exact C.gateVal_mapInput f v ⟨j.val, by simp only [size_mapInput]; exact j.isLt⟩

/-- Internal gate depths of `C.mapInput f` equal those of $C$. -/
@[simp, grind =] lemma gateDepth_mapInput (f : α → β) (C : Circuit α)
    (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gateDepth k = C.gateDepth (k.cast (size_mapInput f C)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateDepth_eq, gateDepth_eq, gates_mapInput]
    dsimp only [Fin.val_cast]
    rw [Gate.depthVal_mapInput]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- `Circuit.mapInput` preserves combinational depth. -/
@[simp, grind =] lemma depth_mapInput (f : α → β) (C : Circuit α) :
    (C.mapInput f).depth = C.depth := by
  dsimp only [depth, wireDepth, mapInput]
  rw [Wire.depthVal_mapInput]
  congr 1; ext j
  exact C.gateDepth_mapInput f ⟨j.val, by simp only [size_mapInput]; exact j.isLt⟩

/-- Pads a circuit $C$ to exact gate size $s \ge C.\mathrm{size}$ by filling trailing dummy stages
$C.\mathrm{size} \le k < s$ with the monotone gate `Gate.inf (.const false) (.const false)` and
casting `C.output` to stage $s$, preserving monotone circuits, evaluation, and depth. -/
def padToSize (C : Circuit α) {s : ℕ} (hs : C.size ≤ s) : Circuit α where
  size := s
  gates k := if hk : k.val < C.size then C.gates ⟨k.val, hk⟩ else .inf (.const false) (.const false)
  output := C.output.castLE hs

/-- `C.padToSize hs` has exact gate size $s$. -/
@[simp, grind =] lemma size_padToSize (C : Circuit α) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).size = s := rfl

/-- Output wire of `C.padToSize hs` is `C.output.castLE hs`. -/
@[simp, grind =] lemma output_padToSize (C : Circuit α) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).output = C.output.castLE hs := rfl

/-- On stages $k < C.\mathrm{size}$, `C.padToSize hs` retains `C.gates ⟨k.val, hk⟩`. -/
lemma gates_padToSize_lt (C : Circuit α) {s : ℕ} (hs : C.size ≤ s)
    (k : Fin (C.padToSize hs).size) (hk : k.val < C.size) :
    (C.padToSize hs).gates k = C.gates ⟨k.val, hk⟩ := by
  simp only [Circuit.padToSize, hk, ↓reduceDIte]

/-- On trailing padded stages $k \ge C.\mathrm{size}$, `C.padToSize hs` places the monotone dummy
gate `Gate.inf (.const false) (.const false)`. -/
lemma gates_padToSize_ge (C : Circuit α) {s : ℕ} (hs : C.size ≤ s)
    (k : Fin (C.padToSize hs).size) (hk : C.size ≤ k.val) :
    (C.padToSize hs).gates k = .inf (.const false) (.const false) := by
  have hnot : ¬ k.val < C.size := by omega
  simp only [Circuit.padToSize, hnot, ↓reduceDIte]

/-- Padding a circuit to a larger size preserves evaluation identically. -/
@[simp, grind =] lemma eval_padToSize [BooleanAlgebra B] (C : Circuit α) {s : ℕ} (hs : C.size ≤ s)
    (v : α → B) : (C.padToSize hs).eval v = C.eval v := by
  rw [eval_def, eval_def, wireVal_def, wireVal_def]
  dsimp only [padToSize]
  rw [Wire.evalVal_castLE]
  congr 1; ext j
  exact gateVal_congr_prefix
    (by simp only [size_padToSize]; exact hs : C.size ≤ (C.padToSize hs).size) le_rfl
    (fun i hi ↦ C.gates_padToSize_lt hs ⟨i, by simp only [size_padToSize]; omega⟩ hi) v j.val j.isLt

/-- Padding a circuit to a larger size preserves combinational depth. -/
@[simp, grind =] lemma depth_padToSize (C : Circuit α) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).depth = C.depth := by
  dsimp only [depth, wireDepth, padToSize]
  rw [Wire.depthVal_castLE]
  congr 1; ext j
  exact gateDepth_congr_prefix
    (by simp only [size_padToSize]; exact hs : C.size ≤ (C.padToSize hs).size) le_rfl
    (fun i hi ↦ C.gates_padToSize_lt hs ⟨i, by simp only [size_padToSize]; omega⟩ hi) j.val j.isLt

end Combinators

end Circuit

/-- A function $f : (\alpha \to B) \to B$ has circuit size at most $s$ if and only if it is
computed by a circuit of exact gate size $s$. -/
lemma hasCircuitSize_iff_exists_size_eq {α B : Type*} [BooleanAlgebra B] {f : (α → B) → B}
    {s : ℕ} :
    HasCircuitSize f s ↔ ∃ C : Circuit α, C.size = s ∧ C.Computes f := by
  constructor
  · rintro ⟨C, hs, hcomp⟩
    exact ⟨C.padToSize hs, C.size_padToSize hs, fun v ↦ (C.eval_padToSize hs v).trans (hcomp v)⟩
  · rintro ⟨C, rfl, hcomp⟩; exact ⟨C, le_rfl, hcomp⟩

/-! ### Two-Variable Parity Separation Witness -/

/-- Explicit $4$-gate, depth-$3$ De Morgan circuit over $\mathrm{Fin}\, 2$ computing two-variable
parity $v(0) \oplus v(1) = (v(0) \lor v(1)) \land \neg(v(0) \land v(1))$. -/
def xorCircuit : Circuit (Fin 2) :=
  ((Circuit.var 0).sup (Circuit.var 1)).inf (((Circuit.var 0).inf (Circuit.var 1)).compl)

/-- Definitional unfolding of `xorCircuit`. -/
lemma xorCircuit_def :
    xorCircuit =
      ((Circuit.var 0).sup (Circuit.var 1)).inf (((Circuit.var 0).inf (Circuit.var 1)).compl) :=
  rfl

/-- `xorCircuit` has exact gate size $4$. -/
@[simp, grind =] lemma size_xorCircuit : xorCircuit.size = 4 := by simp [xorCircuit]

/-- `xorCircuit` has exact combinational depth $3$. -/
@[simp, grind =] lemma depth_xorCircuit : xorCircuit.depth = 3 := by simp [xorCircuit]

/-- `xorCircuit` computes two-variable Boolean parity `fun v ↦ bne (v 0) (v 1)`. -/
lemma computes_xorCircuit : xorCircuit.Computes (fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)) := by
  intro v
  simp only [xorCircuit, Circuit.eval_inf, Circuit.eval_sup, Circuit.eval_compl, Circuit.eval_var,
    Bool.sup_eq_bor, Bool.inf_eq_band, Bool.compl_eq_bnot]
  cases v 0 <;> cases v 1 <;> rfl

/-- Two-variable parity `fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)` cannot be computed by any circuit
of size $0$. -/
lemma not_hasCircuitSize_xor_zero :
    ¬ HasCircuitSize (fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)) 0 := by
  rintro ⟨C, hs, hcomp⟩
  have hsize : C.size = 0 := Nat.eq_zero_of_le_zero hs
  obtain ⟨s, g, out⟩ := C
  dsimp only at hsize; subst hsize
  cases out with
  | const b =>
    have h00 := hcomp (fun _ ↦ false)
    have h10 := hcomp (fun i ↦ if i = 0 then true else false)
    simp only [Circuit.eval_def, Circuit.wireVal_const_bool] at h00 h10
    exact Bool.false_ne_true (h00.symm.trans h10)
  | input x =>
    have h00 := hcomp (fun _ ↦ false)
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
    · have h01 := hcomp (fun i ↦ if i = 0 then false else true)
      simp only [Circuit.eval_def, Circuit.wireVal_input] at h00 h01
      exact Bool.false_ne_true (h00.symm.trans h01)
    · have h10 := hcomp (fun i ↦ if i = 0 then true else false)
      simp only [Circuit.eval_def, Circuit.wireVal_input] at h00 h10
      exact Bool.false_ne_true (h00.symm.trans h10)
  | gate j => exact Fin.elim0 j

/-- Positive and negative non-vacuity witness on `Fin 2 → Bool`: two-variable parity has circuit
size at most $4$ and does not have circuit size $0$. -/
lemma exists_hasCircuitSize_and_not_hasCircuitSize :
    ∃ f : (Fin 2 → Bool) → Bool, HasCircuitSize f 4 ∧ ¬ HasCircuitSize f 0 :=
  ⟨fun v ↦ bne (v 0) (v 1), ⟨xorCircuit, size_xorCircuit.le, computes_xorCircuit⟩,
    not_hasCircuitSize_xor_zero⟩

end BooleanCircuit
