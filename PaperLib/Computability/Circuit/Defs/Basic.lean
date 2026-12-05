module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Straight-Line De Morgan Boolean Circuits and Evaluation

This module formalizes straight-line De Morgan circuits over arbitrary input variable types $\alpha$
and evaluation in general Boolean algebras $B$:

- Stage wires (`Wire α k`) available before gate $k \in \mathbb{N}$: Boolean constants, input
  variables in $\alpha$, and prior gate outputs in $\mathrm{Fin}\, k$, with explicit sum
  equivalences (`Wire.equivSum`), finite cardinalities (`Wire.card`), stage reindexing
  (`Wire.castLE`, `Wire.shiftGates`, `Wire.mapInput`), and stage evaluation (`Wire.evalVal`).
- De Morgan gates (`Gate α k`) over stage-$k$ wires (`Gate.compl`, `Gate.inf`, `Gate.sup`), explicit
  sum-product equivalences (`Gate.equivSum`), exact and quadratic cardinality formulas (`Gate.card`,
  `Gate.card_le`), stage reindexing (`Gate.castLE`, `Gate.shiftGates`, `Gate.mapInput`), Boolean
  algebra evaluation (`Gate.evalVal`), and homomorphism preservation (`Gate.map_evalVal`).
- Acyclic straight-line De Morgan circuits (`Circuit α`), recursive gate and wire evaluation over
  any Boolean algebra (`Circuit.gateVal`, `Circuit.wireVal`, `Circuit.eval`), prefix congruence
  (`Circuit.gateVal_congr_prefix`), naturality along Boolean algebra homomorphisms and order
  isomorphisms (`Circuit.map_eval`, `Circuit.boundedLatticeHom_eval`, `Circuit.orderIso_eval`),
  function computation (`Circuit.Computes`), and size-bounded circuit complexity (`HasCircuitSize`).

## Main declarations

- `BooleanCircuit.Wire`, `BooleanCircuit.Wire.equivSum`, `BooleanCircuit.Wire.card`,
  `BooleanCircuit.Wire.castLE`, `BooleanCircuit.Wire.shiftGates`, `BooleanCircuit.Wire.mapInput`,
  `BooleanCircuit.Wire.evalVal`: stage-$k$ circuit wires, sum equivalence, finite cardinality,
  stage reindexing, and evaluation.
- `BooleanCircuit.Gate`, `BooleanCircuit.Gate.equivSum`, `BooleanCircuit.Gate.card`,
  `BooleanCircuit.Gate.card_le`, `BooleanCircuit.Gate.castLE`, `BooleanCircuit.Gate.shiftGates`,
  `BooleanCircuit.Gate.mapInput`, `BooleanCircuit.Gate.evalVal`: stage-$k$ De Morgan gates,
  cardinality bounds, stage reindexing, and evaluation.
- `BooleanCircuit.Circuit`, `BooleanCircuit.Circuit.gateVal`, `BooleanCircuit.Circuit.wireVal`,
  `BooleanCircuit.Circuit.eval`, `BooleanCircuit.Circuit.map_eval`,
  `BooleanCircuit.Circuit.boundedLatticeHom_eval`, `BooleanCircuit.Circuit.orderIso_eval`,
  `BooleanCircuit.Circuit.Computes`, `BooleanCircuit.HasCircuitSize`,
  `BooleanCircuit.HasCircuitSize.mono`: straight-line De Morgan circuits, Boolean-algebra evaluation
  and naturality, and circuit size complexity.
-/

@[expose] public section

namespace BooleanCircuit

/-! ### Stage Wires -/

/-- A wire available at stage $k \in \mathbb{N}$ of a straight-line Boolean circuit over input
variables $\alpha$: a Boolean constant, an input variable $x \in \alpha$, or the output of an
earlier gate $j \in \mathrm{Fin}\, k$. -/
inductive Wire (α : Type*) (k : ℕ) : Type _ where
  /-- Constant Boolean wire carrying $b \in \mathrm{Bool}$. -/
  | const (b : Bool) : Wire α k
  /-- Primary input wire labeled by variable $x \in \alpha$. -/
  | input (x : α) : Wire α k
  /-- Internal wire referencing an earlier gate $j \in \mathrm{Fin}\, k$. -/
  | gate (j : Fin k) : Wire α k
  deriving DecidableEq

namespace Wire

section EquivAndCard

/-- Explicit equivalence between stage-$k$ wires over $\alpha$ and
$\mathrm{Bool} \oplus \alpha \oplus \mathrm{Fin}\, k$. -/
def equivSum (α : Type*) (k : ℕ) : Wire α k ≃ Bool ⊕ α ⊕ Fin k where
  toFun | .const b => Sum.inl b | .input x => Sum.inr (Sum.inl x) | .gate j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl b => .const b | Sum.inr (Sum.inl x) => .input x | Sum.inr (Sum.inr j) => .gate j
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with b | (x | j) <;> rfl

/-- `Wire.equivSum` maps a constant wire `.const b` to `Sum.inl b`. -/
@[simp, grind =] lemma equivSum_apply_const (α : Type*) (k : ℕ) (b : Bool) :
    equivSum α k (.const b) = Sum.inl b := rfl

/-- `Wire.equivSum` maps an input wire `.input x` to `Sum.inr (Sum.inl x)`. -/
@[simp, grind =] lemma equivSum_apply_input (α : Type*) (k : ℕ) (x : α) :
    equivSum α k (.input x) = Sum.inr (Sum.inl x) := rfl

/-- `Wire.equivSum` maps a gate wire `.gate j` to `Sum.inr (Sum.inr j)`. -/
@[simp, grind =] lemma equivSum_apply_gate (α : Type*) (k : ℕ) (j : Fin k) :
    equivSum α k (.gate j) = Sum.inr (Sum.inr j) := rfl

/-- The inverse of `Wire.equivSum` maps `Sum.inl b` back to `.const b`. -/
@[simp, grind =] lemma equivSum_symm_apply_inl (α : Type*) (k : ℕ) (b : Bool) :
    (equivSum α k).symm (Sum.inl b) = .const b := rfl

/-- The inverse of `Wire.equivSum` maps `Sum.inr (Sum.inl x)` back to `.input x`. -/
@[simp, grind =] lemma equivSum_symm_apply_inr_inl (α : Type*) (k : ℕ) (x : α) :
    (equivSum α k).symm (Sum.inr (Sum.inl x)) = .input x := rfl

/-- The inverse of `Wire.equivSum` maps `Sum.inr (Sum.inr j)` back to `.gate j`. -/
@[simp, grind =] lemma equivSum_symm_apply_inr_inr (α : Type*) (k : ℕ) (j : Fin k) :
    (equivSum α k).symm (Sum.inr (Sum.inr j)) = .gate j := rfl

/-- Finite enumeration of stage-$k$ wires over a finite input alphabet $\alpha$. -/
instance instFintype {α : Type*} [Fintype α] {k : ℕ} : Fintype (Wire α k) :=
  Fintype.ofEquiv _ (equivSum α k).symm

/-- Exact cardinality of stage-$k$ wires: $|\mathrm{Wire}(\alpha, k)| = |\alpha| + k + 2$. -/
@[simp, grind =] lemma card {α : Type*} [Fintype α] (k : ℕ) :
    Fintype.card (Wire α k) = Fintype.card α + k + 2 := by
  rw [Fintype.card_congr (equivSum α k)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; omega

/-- Stage-$k$ wires are nontrivial because the constant wires `false` and `true` are distinct. -/
instance instNontrivial {α : Type*} {k : ℕ} : Nontrivial (Wire α k) :=
  ⟨⟨.const false, .const true, fun h ↦ Bool.false_ne_true (Wire.const.inj h)⟩⟩

end EquivAndCard

section Reindexing

variable {α β γ : Type*} {k m n : ℕ}

/-- Embeds a stage-$k$ wire as a stage-$m$ wire when $k \le m$. -/
def castLE (h : k ≤ m) : Wire α k → Wire α m
  | .const b => .const b | .input x => .input x | .gate j => .gate (j.castLE h)

/-- Definitional unfolding of `Wire.castLE`. -/
lemma castLE_def (h : k ≤ m) (w : Wire α k) :
    w.castLE h =
      match w with | .const b => .const b | .input x => .input x | .gate j => .gate (j.castLE h) :=
  rfl

/-- `Wire.castLE` fixes constant wires. -/
@[simp, grind =] lemma castLE_const (h : k ≤ m) (b : Bool) :
    (Wire.const b : Wire α k).castLE h = .const b := rfl

/-- `Wire.castLE` fixes input wires. -/
@[simp, grind =] lemma castLE_input (h : k ≤ m) (x : α) :
    (Wire.input x : Wire α k).castLE h = .input x := rfl

/-- `Wire.castLE` embeds a gate wire `.gate j` via `Fin.castLE`. -/
@[simp, grind =] lemma castLE_gate (h : k ≤ m) (j : Fin k) :
    (Wire.gate j : Wire α k).castLE h = .gate (j.castLE h) := rfl

/-- `Wire.castLE` along `le_rfl` is the identity on wires. -/
@[simp, grind =] lemma castLE_rfl (w : Wire α k) : w.castLE le_rfl = w := by cases w <;> rfl

/-- Composing two `Wire.castLE` embeddings agrees with a single `Wire.castLE`. -/
@[simp, grind =] lemma castLE_castLE (h₁ : k ≤ m) (h₂ : m ≤ n) (w : Wire α k) :
    (w.castLE h₁).castLE h₂ = w.castLE (le_trans h₁ h₂) := by cases w <;> rfl

/-- Shifts all internal gate indices of a stage-$k$ wire upward by $s \in \mathbb{N}$. -/
def shiftGates (s : ℕ) : Wire α k → Wire α (s + k)
  | .const b => .const b | .input x => .input x | .gate j => .gate ⟨s + j.val, by omega⟩

/-- Definitional unfolding of `Wire.shiftGates`. -/
lemma shiftGates_def (s : ℕ) (w : Wire α k) :
    w.shiftGates s =
      match w with
      | .const b => .const b | .input x => .input x | .gate j => .gate ⟨s + j.val, by omega⟩ := rfl

/-- `Wire.shiftGates` fixes constant wires. -/
@[simp, grind =] lemma shiftGates_const (s : ℕ) (b : Bool) :
    (Wire.const b : Wire α k).shiftGates s = .const b := rfl

/-- `Wire.shiftGates` fixes input wires. -/
@[simp, grind =] lemma shiftGates_input (s : ℕ) (x : α) :
    (Wire.input x : Wire α k).shiftGates s = .input x := rfl

/-- `Wire.shiftGates` shifts the index of a gate wire `.gate j` upward by $s$. -/
@[simp, grind =] lemma shiftGates_gate (s : ℕ) (j : Fin k) :
    (Wire.gate j : Wire α k).shiftGates s = .gate ⟨s + j.val, by omega⟩ := rfl

/-- Relabels input variables along $f : \alpha \to \beta$ on a stage-$k$ wire. -/
def mapInput (f : α → β) : Wire α k → Wire β k
  | .const b => .const b | .input x => .input (f x) | .gate j => .gate j

/-- Definitional unfolding of `Wire.mapInput`. -/
lemma mapInput_def (f : α → β) (w : Wire α k) :
    w.mapInput f =
      match w with | .const b => .const b | .input x => .input (f x) | .gate j => .gate j := rfl

/-- `Wire.mapInput` fixes constant wires. -/
@[simp, grind =] lemma mapInput_const (f : α → β) (b : Bool) :
    (Wire.const b : Wire α k).mapInput f = .const b := rfl

/-- `Wire.mapInput` relabels an input wire `.input x` to `.input (f x)`. -/
@[simp, grind =] lemma mapInput_input (f : α → β) (x : α) :
    (Wire.input x : Wire α k).mapInput f = .input (f x) := rfl

/-- `Wire.mapInput` fixes internal gate wires. -/
@[simp, grind =] lemma mapInput_gate (f : α → β) (j : Fin k) :
    (Wire.gate j : Wire α k).mapInput f = .gate j := rfl

/-- Relabeling input variables by `id` leaves a wire unchanged. -/
@[simp, grind =] lemma mapInput_id (w : Wire α k) : w.mapInput id = w := by cases w <;> rfl

/-- Composition law for `Wire.mapInput`. -/
@[simp, grind =] lemma mapInput_comp (g : β → γ) (f : α → β) (w : Wire α k) :
    (w.mapInput f).mapInput g = w.mapInput (g ∘ f) := by cases w <;> rfl

/-- `Wire.mapInput` commutes with `Wire.castLE`. -/
@[simp, grind =] lemma mapInput_castLE (f : α → β) (h : k ≤ m) (w : Wire α k) :
    (w.castLE h).mapInput f = (w.mapInput f).castLE h := by cases w <;> rfl

/-- `Wire.mapInput` commutes with `Wire.shiftGates`. -/
@[simp, grind =] lemma mapInput_shiftGates (f : α → β) (s : ℕ) (w : Wire α k) :
    (w.shiftGates s).mapInput f = (w.mapInput f).shiftGates s := by cases w <;> rfl

end Reindexing

section Evaluation

variable {α β B B₁ B₂ : Type*} {k m : ℕ}

/-- Evaluates a stage-$k$ wire in a carrier $B$ with $\bot$ and $\top$, given variable valuation
$v : \alpha \to B$ and prior gate values $\mathrm{prev} : \mathrm{Fin}\, k \to B$. -/
def evalVal [Bot B] [Top B] (v : α → B) (prev : Fin k → B) : Wire α k → B
  | .const false => ⊥ | .const true => ⊤ | .input x => v x | .gate j => prev j

/-- Definitional unfolding of `Wire.evalVal`. -/
lemma evalVal_def [Bot B] [Top B] (v : α → B) (prev : Fin k → B) (w : Wire α k) :
    w.evalVal v prev =
      match w with | .const false => ⊥ | .const true => ⊤ | .input x => v x | .gate j => prev j :=
  rfl

/-- Constant `false` wire evaluates to $\bot$. -/
@[simp, grind =] lemma evalVal_const_false [Bot B] [Top B] (v : α → B) (prev : Fin k → B) :
    (Wire.const false : Wire α k).evalVal v prev = ⊥ := rfl

/-- Constant `true` wire evaluates to $\top$. -/
@[simp, grind =] lemma evalVal_const_true [Bot B] [Top B] (v : α → B) (prev : Fin k → B) :
    (Wire.const true : Wire α k).evalVal v prev = ⊤ := rfl

/-- Over `Bool`, a constant wire `.const b` evaluates directly to `b`. -/
@[simp, grind =] lemma evalVal_const_bool (v : α → Bool) (prev : Fin k → Bool) (b : Bool) :
    (Wire.const b : Wire α k).evalVal v prev = b := by cases b <;> rfl

/-- Input wire `.input x` evaluates to `v x`. -/
@[simp, grind =] lemma evalVal_input [Bot B] [Top B] (v : α → B) (prev : Fin k → B) (x : α) :
    (Wire.input x : Wire α k).evalVal v prev = v x := rfl

/-- Internal gate wire `.gate j` evaluates to `prev j`. -/
@[simp, grind =] lemma evalVal_gate [Bot B] [Top B] (v : α → B) (prev : Fin k → B) (j : Fin k) :
    (Wire.gate j : Wire α k).evalVal v prev = prev j := rfl

/-- Evaluating a stage-cast wire `w.castLE h` pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma evalVal_castLE [Bot B] [Top B] (h : k ≤ m) (v : α → B) (prev : Fin m → B)
    (w : Wire α k) : (w.castLE h).evalVal v prev = w.evalVal v (fun j ↦ prev (j.castLE h)) := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

/-- Evaluating a shifted wire `w.shiftGates s` pulls back `prev` by adding $s$ to gate indices. -/
@[simp, grind =] lemma evalVal_shiftGates [Bot B] [Top B] (s : ℕ) (v : α → B)
    (prev : Fin (s + k) → B) (w : Wire α k) :
    (w.shiftGates s).evalVal v prev = w.evalVal v (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

/-- Evaluating a relabeled wire `w.mapInput f` at $v$ equals evaluating `w` at $v \circ f$. -/
@[simp, grind =] lemma evalVal_mapInput [Bot B] [Top B] (f : α → β) (v : β → B) (prev : Fin k → B)
    (w : Wire α k) : (w.mapInput f).evalVal v prev = w.evalVal (v ∘ f) prev := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

/-- Wire evaluation commutes with any map $\varphi : B_1 \to B_2$ preserving $\bot$ and $\top$. -/
lemma map_evalVal [Bot B₁] [Top B₁] [Bot B₂] [Top B₂] (φ : B₁ → B₂)
    (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤) (v : α → B₁) (prev : Fin k → B₁) (w : Wire α k) :
    φ (w.evalVal v prev) = w.evalVal (φ ∘ v) (φ ∘ prev) := by
  cases w with
  | const b =>
    cases b with
    | false => exact hbot
    | true => exact htop
  | input _ => rfl
  | gate _ => rfl

end Evaluation

end Wire

/-! ### De Morgan Gates -/

/-- A De Morgan gate at stage $k \in \mathbb{N}$ over input variables $\alpha$: unary complement
(`compl`), binary fan-in-$2$ meet (`inf`), or binary fan-in-$2$ join (`sup`) of stage-$k$ wires. -/
inductive Gate (α : Type*) (k : ℕ) : Type _ where
  /-- Unary Boolean complement gate $\neg w$. -/
  | compl (w : Wire α k) : Gate α k
  /-- Binary conjunction / meet gate $w_1 \sqcap w_2$. -/
  | inf (w₁ w₂ : Wire α k) : Gate α k
  /-- Binary disjunction / join gate $w_1 \sqcup w_2$. -/
  | sup (w₁ w₂ : Wire α k) : Gate α k
  deriving DecidableEq

namespace Gate

section EquivAndCard

/-- Explicit equivalence between stage-$k$ De Morgan gates and
$\mathrm{Wire}(\alpha, k) \oplus (\mathrm{Wire}(\alpha, k) \times \mathrm{Wire}(\alpha, k)) \oplus
(\mathrm{Wire}(\alpha, k) \times \mathrm{Wire}(\alpha, k))$. -/
def equivSum (α : Type*) (k : ℕ) :
    Gate α k ≃ Wire α k ⊕ (Wire α k × Wire α k) ⊕ (Wire α k × Wire α k) where
  toFun
    | .compl w => Sum.inl w
    | .inf w₁ w₂ => Sum.inr (Sum.inl (w₁, w₂))
    | .sup w₁ w₂ => Sum.inr (Sum.inr (w₁, w₂))
  invFun
    | Sum.inl w => .compl w | Sum.inr (Sum.inl p) => .inf p.1 p.2
    | Sum.inr (Sum.inr p) => .sup p.1 p.2
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with w | (⟨w₁, w₂⟩ | ⟨w₁, w₂⟩) <;> rfl

/-- `Gate.equivSum` maps a complement gate `.compl w` to `Sum.inl w`. -/
@[simp, grind =] lemma equivSum_apply_compl (α : Type*) (k : ℕ) (w : Wire α k) :
    equivSum α k (.compl w) = Sum.inl w := rfl

/-- `Gate.equivSum` maps a meet gate `.inf w₁ w₂` to `Sum.inr (Sum.inl (w₁, w₂))`. -/
@[simp, grind =] lemma equivSum_apply_inf (α : Type*) (k : ℕ) (w₁ w₂ : Wire α k) :
    equivSum α k (.inf w₁ w₂) = Sum.inr (Sum.inl (w₁, w₂)) := rfl

/-- `Gate.equivSum` maps a join gate `.sup w₁ w₂` to `Sum.inr (Sum.inr (w₁, w₂))`. -/
@[simp, grind =] lemma equivSum_apply_sup (α : Type*) (k : ℕ) (w₁ w₂ : Wire α k) :
    equivSum α k (.sup w₁ w₂) = Sum.inr (Sum.inr (w₁, w₂)) := rfl

/-- The inverse of `Gate.equivSum` maps `Sum.inl w` back to `.compl w`. -/
@[simp, grind =] lemma equivSum_symm_apply_inl (α : Type*) (k : ℕ) (w : Wire α k) :
    (equivSum α k).symm (Sum.inl w) = .compl w := rfl

/-- The inverse of `Gate.equivSum` maps `Sum.inr (Sum.inl p)` back to `.inf p.1 p.2`. -/
@[simp, grind =] lemma equivSum_symm_apply_inr_inl (α : Type*) (k : ℕ) (p : Wire α k × Wire α k) :
    (equivSum α k).symm (Sum.inr (Sum.inl p)) = .inf p.1 p.2 := rfl

/-- The inverse of `Gate.equivSum` maps `Sum.inr (Sum.inr p)` back to `.sup p.1 p.2`. -/
@[simp, grind =] lemma equivSum_symm_apply_inr_inr (α : Type*) (k : ℕ) (p : Wire α k × Wire α k) :
    (equivSum α k).symm (Sum.inr (Sum.inr p)) = .sup p.1 p.2 := rfl

/-- Finite enumeration of stage-$k$ De Morgan gates over a finite input alphabet $\alpha$. -/
instance instFintype {α : Type*} [Fintype α] {k : ℕ} : Fintype (Gate α k) :=
  Fintype.ofEquiv _ (equivSum α k).symm

/-- Exact cardinality of stage-$k$ De Morgan gates:
$|\mathrm{Gate}(\alpha, k)| = (|\alpha| + k + 2) + 2(|\alpha| + k + 2)^2$. -/
@[simp, grind =] lemma card {α : Type*} [Fintype α] (k : ℕ) :
    Fintype.card (Gate α k) =
      (Fintype.card α + k + 2) + 2 * (Fintype.card α + k + 2) ^ 2 := by
  rw [Fintype.card_congr (equivSum α k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Wire.card, sq]; omega

/-- Quadratic upper bound on the number of stage-$k$ De Morgan gates:
$|\mathrm{Gate}(\alpha, k)| \le 3(|\alpha| + k + 2)^2$. -/
lemma card_le {α : Type*} [Fintype α] (k : ℕ) :
    Fintype.card (Gate α k) ≤ 3 * (Fintype.card α + k + 2) ^ 2 := by
  rw [card]
  have hlin : Fintype.card α + k + 2 ≤ (Fintype.card α + k + 2) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  omega

/-- Stage-$k$ De Morgan gates are nontrivial for any input type $\alpha$ and stage $k$. -/
instance instNontrivial {α : Type*} {k : ℕ} : Nontrivial (Gate α k) :=
  ⟨⟨.compl (.const false), .compl (.const true),
    fun h ↦ Bool.false_ne_true (Wire.const.inj (Gate.compl.inj h))⟩⟩

end EquivAndCard

section Reindexing

variable {α β γ : Type*} {k m n : ℕ}

/-- Embeds a stage-$k$ gate as a stage-$m$ gate when $k \le m$. -/
def castLE (h : k ≤ m) : Gate α k → Gate α m
  | .compl w => .compl (w.castLE h)
  | .inf w₁ w₂ => .inf (w₁.castLE h) (w₂.castLE h)
  | .sup w₁ w₂ => .sup (w₁.castLE h) (w₂.castLE h)

/-- Definitional unfolding of `Gate.castLE`. -/
lemma castLE_def (h : k ≤ m) (g : Gate α k) :
    g.castLE h =
      match g with
      | .compl w => .compl (w.castLE h)
      | .inf w₁ w₂ => .inf (w₁.castLE h) (w₂.castLE h)
      | .sup w₁ w₂ => .sup (w₁.castLE h) (w₂.castLE h) := rfl

/-- `Gate.castLE` on a complement gate casts its operand wire. -/
@[simp, grind =] lemma castLE_compl (h : k ≤ m) (w : Wire α k) :
    (Gate.compl w).castLE h = .compl (w.castLE h) := rfl

/-- `Gate.castLE` on a meet gate casts both operand wires. -/
@[simp, grind =] lemma castLE_inf (h : k ≤ m) (w₁ w₂ : Wire α k) :
    (Gate.inf w₁ w₂).castLE h = .inf (w₁.castLE h) (w₂.castLE h) := rfl

/-- `Gate.castLE` on a join gate casts both operand wires. -/
@[simp, grind =] lemma castLE_sup (h : k ≤ m) (w₁ w₂ : Wire α k) :
    (Gate.sup w₁ w₂).castLE h = .sup (w₁.castLE h) (w₂.castLE h) := rfl

/-- `Gate.castLE` along `le_rfl` is the identity on gates. -/
@[simp, grind =] lemma castLE_rfl (g : Gate α k) : g.castLE le_rfl = g := by cases g <;> simp

/-- Composing two `Gate.castLE` embeddings agrees with a single `Gate.castLE`. -/
@[simp, grind =] lemma castLE_castLE (h₁ : k ≤ m) (h₂ : m ≤ n) (g : Gate α k) :
    (g.castLE h₁).castLE h₂ = g.castLE (le_trans h₁ h₂) := by cases g <;> simp

/-- Shifts all internal gate indices referenced by a stage-$k$ gate upward by $s \in \mathbb{N}$. -/
def shiftGates (s : ℕ) : Gate α k → Gate α (s + k)
  | .compl w => .compl (w.shiftGates s)
  | .inf w₁ w₂ => .inf (w₁.shiftGates s) (w₂.shiftGates s)
  | .sup w₁ w₂ => .sup (w₁.shiftGates s) (w₂.shiftGates s)

/-- Definitional unfolding of `Gate.shiftGates`. -/
lemma shiftGates_def (s : ℕ) (g : Gate α k) :
    g.shiftGates s =
      match g with
      | .compl w => .compl (w.shiftGates s)
      | .inf w₁ w₂ => .inf (w₁.shiftGates s) (w₂.shiftGates s)
      | .sup w₁ w₂ => .sup (w₁.shiftGates s) (w₂.shiftGates s) := rfl

/-- `Gate.shiftGates` on a complement gate shifts its operand wire. -/
@[simp, grind =] lemma shiftGates_compl (s : ℕ) (w : Wire α k) :
    (Gate.compl w).shiftGates s = .compl (w.shiftGates s) := rfl

/-- `Gate.shiftGates` on a meet gate shifts both operand wires. -/
@[simp, grind =] lemma shiftGates_inf (s : ℕ) (w₁ w₂ : Wire α k) :
    (Gate.inf w₁ w₂).shiftGates s = .inf (w₁.shiftGates s) (w₂.shiftGates s) := rfl

/-- `Gate.shiftGates` on a join gate shifts both operand wires. -/
@[simp, grind =] lemma shiftGates_sup (s : ℕ) (w₁ w₂ : Wire α k) :
    (Gate.sup w₁ w₂).shiftGates s = .sup (w₁.shiftGates s) (w₂.shiftGates s) := rfl

/-- Relabels input variables along $f : \alpha \to \beta$ on a stage-$k$ gate. -/
def mapInput (f : α → β) : Gate α k → Gate β k
  | .compl w => .compl (w.mapInput f)
  | .inf w₁ w₂ => .inf (w₁.mapInput f) (w₂.mapInput f)
  | .sup w₁ w₂ => .sup (w₁.mapInput f) (w₂.mapInput f)

/-- Definitional unfolding of `Gate.mapInput`. -/
lemma mapInput_def (f : α → β) (g : Gate α k) :
    g.mapInput f =
      match g with
      | .compl w => .compl (w.mapInput f)
      | .inf w₁ w₂ => .inf (w₁.mapInput f) (w₂.mapInput f)
      | .sup w₁ w₂ => .sup (w₁.mapInput f) (w₂.mapInput f) := rfl

/-- `Gate.mapInput` on a complement gate relabels its operand wire. -/
@[simp, grind =] lemma mapInput_compl (f : α → β) (w : Wire α k) :
    (Gate.compl w).mapInput f = .compl (w.mapInput f) := rfl

/-- `Gate.mapInput` on a meet gate relabels both operand wires. -/
@[simp, grind =] lemma mapInput_inf (f : α → β) (w₁ w₂ : Wire α k) :
    (Gate.inf w₁ w₂).mapInput f = .inf (w₁.mapInput f) (w₂.mapInput f) := rfl

/-- `Gate.mapInput` on a join gate relabels both operand wires. -/
@[simp, grind =] lemma mapInput_sup (f : α → β) (w₁ w₂ : Wire α k) :
    (Gate.sup w₁ w₂).mapInput f = .sup (w₁.mapInput f) (w₂.mapInput f) := rfl

/-- Relabeling input variables by `id` leaves a gate unchanged. -/
@[simp, grind =] lemma mapInput_id (g : Gate α k) : g.mapInput id = g := by cases g <;> simp

/-- Composition law for `Gate.mapInput`. -/
@[simp, grind =] lemma mapInput_comp (h : β → γ) (f : α → β) (g : Gate α k) :
    (g.mapInput f).mapInput h = g.mapInput (h ∘ f) := by cases g <;> simp

/-- `Gate.mapInput` commutes with `Gate.castLE`. -/
@[simp, grind =] lemma mapInput_castLE (f : α → β) (h : k ≤ m) (g : Gate α k) :
    (g.castLE h).mapInput f = (g.mapInput f).castLE h := by cases g <;> simp

/-- `Gate.mapInput` commutes with `Gate.shiftGates`. -/
@[simp, grind =] lemma mapInput_shiftGates (f : α → β) (s : ℕ) (g : Gate α k) :
    (g.shiftGates s).mapInput f = (g.mapInput f).shiftGates s := by cases g <;> simp

end Reindexing

section Evaluation

variable {α β B B₁ B₂ : Type*} {k m : ℕ}

/-- Evaluates a stage-$k$ De Morgan gate in a Boolean algebra $B$ given variable valuation
$v : \alpha \to B$ and prior gate values $\mathrm{prev} : \mathrm{Fin}\, k \to B$. -/
def evalVal [BooleanAlgebra B] (v : α → B) (prev : Fin k → B) : Gate α k → B
  | .compl w => (w.evalVal v prev)ᶜ
  | .inf w₁ w₂ => w₁.evalVal v prev ⊓ w₂.evalVal v prev
  | .sup w₁ w₂ => w₁.evalVal v prev ⊔ w₂.evalVal v prev

/-- Definitional unfolding of `Gate.evalVal`. -/
lemma evalVal_def [BooleanAlgebra B] (v : α → B) (prev : Fin k → B) (g : Gate α k) :
    g.evalVal v prev =
      match g with
      | .compl w => (w.evalVal v prev)ᶜ
      | .inf w₁ w₂ => w₁.evalVal v prev ⊓ w₂.evalVal v prev
      | .sup w₁ w₂ => w₁.evalVal v prev ⊔ w₂.evalVal v prev := rfl

/-- Evaluating a complement gate computes the Boolean complement of its operand wire value. -/
@[simp, grind =] lemma evalVal_compl [BooleanAlgebra B] (v : α → B) (prev : Fin k → B)
    (w : Wire α k) : (Gate.compl w).evalVal v prev = (w.evalVal v prev)ᶜ := rfl

/-- Evaluating a meet gate computes the meet of its operand wire values. -/
@[simp, grind =] lemma evalVal_inf [BooleanAlgebra B] (v : α → B) (prev : Fin k → B)
    (w₁ w₂ : Wire α k) :
    (Gate.inf w₁ w₂).evalVal v prev = w₁.evalVal v prev ⊓ w₂.evalVal v prev := rfl

/-- Evaluating a join gate computes the join of its operand wire values. -/
@[simp, grind =] lemma evalVal_sup [BooleanAlgebra B] (v : α → B) (prev : Fin k → B)
    (w₁ w₂ : Wire α k) :
    (Gate.sup w₁ w₂).evalVal v prev = w₁.evalVal v prev ⊔ w₂.evalVal v prev := rfl

/-- Evaluating a stage-cast gate `g.castLE h` pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma evalVal_castLE [BooleanAlgebra B] (h : k ≤ m) (v : α → B)
    (prev : Fin m → B) (g : Gate α k) :
    (g.castLE h).evalVal v prev = g.evalVal v (fun j ↦ prev (j.castLE h)) := by cases g <;> simp

/-- Evaluating a shifted gate `g.shiftGates s` pulls back `prev` by adding $s$ to gate indices. -/
@[simp, grind =] lemma evalVal_shiftGates [BooleanAlgebra B] (s : ℕ) (v : α → B)
    (prev : Fin (s + k) → B) (g : Gate α k) :
    (g.shiftGates s).evalVal v prev = g.evalVal v (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  cases g <;> simp

/-- Evaluating a relabeled gate `g.mapInput f` at $v$ equals evaluating `g` at $v \circ f$. -/
@[simp, grind =] lemma evalVal_mapInput [BooleanAlgebra B] (f : α → β) (v : β → B)
    (prev : Fin k → B) (g : Gate α k) :
    (g.mapInput f).evalVal v prev = g.evalVal (v ∘ f) prev := by cases g <;> simp

/-- Gate evaluation commutes with any Boolean-algebra homomorphism $\varphi : B_1 \to B_2$
preserving complement, meet, join, $\bot$, and $\top$. -/
lemma map_evalVal [BooleanAlgebra B₁] [BooleanAlgebra B₂] (φ : B₁ → B₂)
    (hcompl : ∀ a, φ aᶜ = (φ a)ᶜ) (hinf : ∀ a b, φ (a ⊓ b) = φ a ⊓ φ b)
    (hsup : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤)
    (v : α → B₁) (prev : Fin k → B₁) (g : Gate α k) :
    φ (g.evalVal v prev) = g.evalVal (φ ∘ v) (φ ∘ prev) := by
  cases g with
  | compl w => rw [evalVal_compl, evalVal_compl, hcompl, Wire.map_evalVal φ hbot htop]
  | inf w₁ w₂ =>
    rw [evalVal_inf, evalVal_inf, hinf, Wire.map_evalVal φ hbot htop, Wire.map_evalVal φ hbot htop]
  | sup w₁ w₂ =>
    rw [evalVal_sup, evalVal_sup, hsup, Wire.map_evalVal φ hbot htop, Wire.map_evalVal φ hbot htop]

end Evaluation

end Gate

/-! ### Straight-Line De Morgan Circuits -/

/-- A straight-line De Morgan circuit over input variable type $\alpha$: a gate count `size`, a
topologically ordered sequence of gates where gate $k$ draws inputs only from stage-$k$ wires
`Gate α k.val`, and a terminal `output` wire at stage `size`. -/
@[ext]
structure Circuit (α : Type*) where
  /-- Total number of internal De Morgan gates in the circuit. -/
  size : ℕ
  /-- Dependent sequence of internal gates, where gate $k$ takes stage-$k$ wires. -/
  gates : (k : Fin size) → Gate α k.val
  /-- Terminal output wire drawn from constants, inputs, or any of the `size` gates. -/
  output : Wire α size

namespace Circuit

section Evaluation

variable {α B B₁ B₂ : Type*}

/-- Projection of `size` from `Circuit.mk s g o`. -/
@[simp] lemma mk_size (s : ℕ) (g : (k : Fin s) → Gate α k.val) (o : Wire α s) :
    (Circuit.mk s g o).size = s := rfl

/-- Projection of `gates` from `Circuit.mk s g o`. -/
@[simp] lemma mk_gates (s : ℕ) (g : (k : Fin s) → Gate α k.val) (o : Wire α s) :
    (Circuit.mk s g o).gates = g := rfl

/-- Projection of `output` from `Circuit.mk s g o`. -/
@[simp] lemma mk_output (s : ℕ) (g : (k : Fin s) → Gate α k.val) (o : Wire α s) :
    (Circuit.mk s g o).output = o := rfl

/-- Over any input type $\alpha$, `Circuit α` is nontrivial. -/
instance instNontrivial : Nontrivial (Circuit α) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, ⟨1, fun _ ↦ .compl (.const false), .const false⟩,
    fun h ↦ Nat.zero_ne_one (congrArg size h)⟩⟩

/-- Value computed at internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$ of circuit $C$ in a
Boolean algebra $B$ under variable valuation $v : \alpha \to B$. -/
def gateVal [BooleanAlgebra B] (C : Circuit α) (v : α → B) (k : Fin C.size) : B :=
  (C.gates k).evalVal v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `Circuit.gateVal` in terms of `Gate.evalVal`. -/
lemma gateVal_eq [BooleanAlgebra B] (C : Circuit α) (v : α → B) (k : Fin C.size) :
    C.gateVal v k =
      (C.gates k).evalVal v
        (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateVal]

/-- Congruence of `Circuit.gateVal` under pointwise equality of input valuations. -/
lemma gateVal_congr [BooleanAlgebra B] (C : Circuit α) {v₁ v₂ : α → B}
    (hv : ∀ x, v₁ x = v₂ x) (k : Fin C.size) :
    C.gateVal v₁ k = C.gateVal v₂ k := by rw [funext hv]

/-- Prefix-agreement invariance of `Circuit.gateVal`: if two circuits share the first $m$ gates,
their gate values agree at every gate index $k < m$. -/
lemma gateVal_congr_prefix [BooleanAlgebra B] {C₁ C₂ : Circuit α} {m : ℕ}
    (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (v : α → B) (k : ℕ) (hk : k < m) :
    C₁.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [gateVal_eq, gateVal_eq, hg n hk]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Value carried by a stage-$k$ wire $w$ ($k \le C.\mathrm{size}$) in circuit $C$ under variable
valuation $v : \alpha \to B$. -/
def wireVal [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k : ℕ} (hk : k ≤ C.size)
    (w : Wire α k) : B :=
  w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional unfolding of `Circuit.wireVal`. -/
lemma wireVal_def [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k : ℕ} (hk : k ≤ C.size)
    (w : Wire α k) :
    C.wireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := rfl

/-- Constant `false` wire evaluates to $\bot$ inside any circuit. -/
@[simp, grind =] lemma wireVal_const_false [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k : ℕ}
    (hk : k ≤ C.size) : C.wireVal v hk (.const false) = ⊥ := rfl

/-- Constant `true` wire evaluates to $\top$ inside any circuit. -/
@[simp, grind =] lemma wireVal_const_true [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k : ℕ}
    (hk : k ≤ C.size) : C.wireVal v hk (.const true) = ⊤ := rfl

/-- Over `Bool`, a constant wire `.const b` evaluates directly to `b` inside any circuit. -/
@[simp, grind =] lemma wireVal_const_bool (C : Circuit α) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (b : Bool) : C.wireVal v hk (.const b) = b := by cases b <;> rfl

/-- Input wire `.input x` evaluates to `v x` inside any circuit. -/
@[simp, grind =] lemma wireVal_input [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k : ℕ}
    (hk : k ≤ C.size) (x : α) : C.wireVal v hk (.input x) = v x := rfl

/-- Internal gate wire `.gate j` evaluates to the corresponding `Circuit.gateVal`. -/
@[simp, grind =] lemma wireVal_gate [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k : ℕ}
    (hk : k ≤ C.size) (j : Fin k) :
    C.wireVal v hk (.gate j) = C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Stage inclusion `Wire.castLE` preserves circuit wire evaluation. -/
@[simp, grind =] lemma wireVal_castLE [BooleanAlgebra B] (C : Circuit α) (v : α → B) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ C.size) (w : Wire α k) :
    C.wireVal v hm (w.castLE hkm) = C.wireVal v (le_trans hkm hm) w := by simp [wireVal]

/-- Output value computed by circuit $C$ in Boolean algebra $B$ at valuation $v : \alpha \to B$. -/
def eval [BooleanAlgebra B] (C : Circuit α) (v : α → B) : B := C.wireVal v le_rfl C.output

/-- Definitional unfolding of `Circuit.eval` in terms of `Circuit.wireVal`. -/
lemma eval_def [BooleanAlgebra B] (C : Circuit α) (v : α → B) :
    C.eval v = C.wireVal v le_rfl C.output := rfl

/-- Congruence of `Circuit.eval` under pointwise equality of input valuations. -/
lemma eval_congr [BooleanAlgebra B] (C : Circuit α) {v₁ v₂ : α → B} (hv : ∀ x, v₁ x = v₂ x) :
    C.eval v₁ = C.eval v₂ := by rw [funext hv]

/-- Naturality of `Circuit.gateVal` along any Boolean-algebra map $\varphi : B_1 \to B_2$. -/
lemma map_gateVal [BooleanAlgebra B₁] [BooleanAlgebra B₂] (C : Circuit α) (φ : B₁ → B₂)
    (hcompl : ∀ a, φ aᶜ = (φ a)ᶜ) (hinf : ∀ a b, φ (a ⊓ b) = φ a ⊓ φ b)
    (hsup : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤)
    (v : α → B₁) (k : Fin C.size) :
    φ (C.gateVal v k) = C.gateVal (φ ∘ v) k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateVal_eq, gateVal_eq, Gate.map_evalVal φ hcompl hinf hsup hbot htop]
    congr 1; ext j; exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Naturality of `Circuit.wireVal` along any Boolean-algebra map $\varphi : B_1 \to B_2$. -/
lemma map_wireVal [BooleanAlgebra B₁] [BooleanAlgebra B₂] (C : Circuit α) (φ : B₁ → B₂)
    (hcompl : ∀ a, φ aᶜ = (φ a)ᶜ) (hinf : ∀ a b, φ (a ⊓ b) = φ a ⊓ φ b)
    (hsup : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤)
    (v : α → B₁) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    φ (C.wireVal v hk w) = C.wireVal (φ ∘ v) hk w := by
  rw [wireVal_def, wireVal_def, Wire.map_evalVal φ hbot htop]
  congr 1; ext j
  exact C.map_gateVal φ hcompl hinf hsup hbot htop v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

/-- Naturality of circuit evaluation along any Boolean-algebra homomorphism $\varphi : B_1 \to B_2$
preserving complement, meet, join, $\bot$, and $\top$. -/
lemma map_eval [BooleanAlgebra B₁] [BooleanAlgebra B₂] (C : Circuit α) (φ : B₁ → B₂)
    (hcompl : ∀ a, φ aᶜ = (φ a)ᶜ) (hinf : ∀ a b, φ (a ⊓ b) = φ a ⊓ φ b)
    (hsup : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤) (v : α → B₁) :
    φ (C.eval v) = C.eval (φ ∘ v) :=
  C.map_wireVal φ hcompl hinf hsup hbot htop v le_rfl C.output

/-- Naturality of circuit evaluation along any bundled `BoundedLatticeHomClass` morphism between
Boolean algebras. -/
lemma boundedLatticeHom_eval {F : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂] (C : Circuit α) (φ : F) (v : α → B₁) :
    φ (C.eval v) = C.eval (φ ∘ v) :=
  C.map_eval φ (map_compl' φ) (map_inf φ) (map_sup φ) (map_bot φ) (map_top φ) v

/-- Naturality of circuit evaluation along an order isomorphism `e : B₁ ≃o B₂` between Boolean
algebras. -/
@[simp] lemma orderIso_eval [BooleanAlgebra B₁] [BooleanAlgebra B₂] (C : Circuit α)
    (e : B₁ ≃o B₂) (v : α → B₁) : e (C.eval v) = C.eval (e ∘ v) :=
  C.boundedLatticeHom_eval e v

/-- A circuit $C$ computes $f : (\alpha \to B) \to B$ if $C.\mathrm{eval}(v) = f(v)$ for all $v$. -/
def Computes [BooleanAlgebra B] (C : Circuit α) (f : (α → B) → B) : Prop :=
  ∀ v, C.eval v = f v

/-- Definitional unfolding of `Circuit.Computes`. -/
lemma computes_def [BooleanAlgebra B] (C : Circuit α) (f : (α → B) → B) :
    C.Computes f = ∀ v, C.eval v = f v := rfl

/-- Equivalence unfolding `Circuit.Computes` to pointwise equality of `Circuit.eval`. -/
@[simp, grind =] lemma computes_iff [BooleanAlgebra B] {C : Circuit α} {f : (α → B) → B} :
    C.Computes f ↔ ∀ v, C.eval v = f v := Iff.rfl

/-- Positive and negative non-vacuity witness for `Circuit.Computes` over any nontrivial $B$. -/
lemma exists_computes_and_not_computes [BooleanAlgebra B] [Nontrivial B] :
    ∃ (C₁ C₂ : Circuit α),
      C₁.Computes (fun _ : α → B ↦ ⊤) ∧ ¬ C₂.Computes (fun _ : α → B ↦ ⊤) :=
  ⟨⟨0, fun k ↦ Fin.elim0 k, .const true⟩, ⟨0, fun k ↦ Fin.elim0 k, .const false⟩,
    fun _ ↦ rfl, fun h ↦ bot_ne_top (h fun _ ↦ ⊥)⟩

end Evaluation

end Circuit

/-- A function $f : (\alpha \to B) \to B$ over a Boolean algebra $B$ has De Morgan circuit size at
most $s \in \mathbb{N}$ if some circuit $C$ with $C.\mathrm{size} \le s$ computes $f$. -/
def HasCircuitSize {α B : Type*} [BooleanAlgebra B] (f : (α → B) → B) (s : ℕ) : Prop :=
  ∃ C : Circuit α, C.size ≤ s ∧ C.Computes f

/-- Definitional unfolding of `HasCircuitSize`. -/
lemma hasCircuitSize_def {α B : Type*} [BooleanAlgebra B] (f : (α → B) → B) (s : ℕ) :
    HasCircuitSize f s = ∃ C : Circuit α, C.size ≤ s ∧ C.Computes f := rfl

/-- Equivalence unfolding `HasCircuitSize` to existence of a circuit of size at most $s$. -/
@[simp, grind =] lemma hasCircuitSize_iff {α B : Type*} [BooleanAlgebra B] {f : (α → B) → B}
    {s : ℕ} : HasCircuitSize f s ↔ ∃ C : Circuit α, C.size ≤ s ∧ C.Computes f := Iff.rfl

/-- Upward monotonicity of `HasCircuitSize` in the size bound $s \le t$. -/
lemma HasCircuitSize.mono {α B : Type*} [BooleanAlgebra B] {f : (α → B) → B} {s t : ℕ}
    (h : HasCircuitSize f s) (hst : s ≤ t) : HasCircuitSize f t := by
  rcases h with ⟨C, hsize, hcomp⟩; exact ⟨C, le_trans hsize hst, hcomp⟩

end BooleanCircuit
