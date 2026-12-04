module

public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Ring

/-!
# Combinational Depth, Circuit Combinators, and Size Complexity for Arithmetic Circuits

This module extends `PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit` with:

1. **Combinational depth semantics**:
   `NumericalAnalysis.ArithmeticWire.depthVal`, `NumericalAnalysis.ArithmeticGate.depthVal`,
   `NumericalAnalysis.ArithmeticCircuit.gateDepth`, `NumericalAnalysis.ArithmeticCircuit.wireDepth`,
   and `NumericalAnalysis.ArithmeticCircuit.depth`, together with positivity (`one_le_depthVal`,
   `one_le_gateDepth`), prefix congruence (`gateDepth_congr_prefix`, `wireDepth_congr_prefix`),
   universal bounds (`depth_le_size`, `depth_eq_zero_of_size_eq_zero`), and exact/bounded depth
   laws for `id`, `wireMap`, `mapInput`, `reindexOutput`, `prod`, `comp`, and `finPi`.
2. **Zero-gate, single-gate, dependent product, and size-padding combinators**:
   `NumericalAnalysis.ArithmeticCircuit.const`, `NumericalAnalysis.ArithmeticCircuit.proj`,
   `NumericalAnalysis.ArithmeticCircuit.singleGate`, `NumericalAnalysis.ArithmeticCircuit.addPair`,
   `NumericalAnalysis.ArithmeticCircuit.subPair` (using native `ArithmeticOp.sub` in size `1` and
   depth `1`), `NumericalAnalysis.ArithmeticCircuit.mulPair`,
   `NumericalAnalysis.ArithmeticCircuit.divPair`, `NumericalAnalysis.ArithmeticCircuit.smulWire`,
   `NumericalAnalysis.ArithmeticCircuit.piFin`, and `NumericalAnalysis.ArithmeticCircuit.padToSize`.
3. **Circuit size complexity and separation witnesses**:
   `NumericalAnalysis.ArithmeticCircuit.Computes`, `NumericalAnalysis.HasCircuitSize`,
   `NumericalAnalysis.HasCircuitSize.mono`, `NumericalAnalysis.hasCircuitSize_iff_exists_size_eq`,
   and the concrete two-variable multiplication witness (`NumericalAnalysis.mulPairCircuit`,
   `NumericalAnalysis.not_hasCircuitSize_mul_zero`,
   `NumericalAnalysis.exists_hasCircuitSize_and_not_hasCircuitSize`).

## Main declarations

- **Wire and gate depth**:
  `NumericalAnalysis.ArithmeticWire.depthVal`, `NumericalAnalysis.ArithmeticWire.depthVal_def`,
  `NumericalAnalysis.ArithmeticWire.depthVal_substWire_le`,
  `NumericalAnalysis.ArithmeticGate.depthVal`, `NumericalAnalysis.ArithmeticGate.depthVal_def`,
  `NumericalAnalysis.ArithmeticGate.one_le_depthVal`,
  `NumericalAnalysis.ArithmeticGate.depthVal_substGate_le`.
- **Circuit depth**:
  `NumericalAnalysis.ArithmeticCircuit.gateDepth`,
  `NumericalAnalysis.ArithmeticCircuit.gateDepth_eq`,
  `NumericalAnalysis.ArithmeticCircuit.gateDepth_congr_prefix`,
  `NumericalAnalysis.ArithmeticCircuit.wireDepth`,
  `NumericalAnalysis.ArithmeticCircuit.wireDepth_def`,
  `NumericalAnalysis.ArithmeticCircuit.depth`, `NumericalAnalysis.ArithmeticCircuit.depth_def`,
  `NumericalAnalysis.ArithmeticCircuit.depth_le_iff`,
  `NumericalAnalysis.ArithmeticCircuit.wireDepth_output_le_depth`,
  `NumericalAnalysis.ArithmeticCircuit.depth_le_size`,
  `NumericalAnalysis.ArithmeticCircuit.depth_eq_zero_of_size_eq_zero`,
  `NumericalAnalysis.ArithmeticCircuit.depth_id`,
  `NumericalAnalysis.ArithmeticCircuit.depth_wireMap`,
  `NumericalAnalysis.ArithmeticCircuit.depth_mapInput`,
  `NumericalAnalysis.ArithmeticCircuit.depth_reindexOutput_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_prod_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_comp_le`,
  `NumericalAnalysis.ArithmeticCircuit.depth_finPi_le`.
- **Primitive combinators and padding**:
  `NumericalAnalysis.ArithmeticCircuit.const`, `NumericalAnalysis.ArithmeticCircuit.proj`,
  `NumericalAnalysis.ArithmeticCircuit.singleGate`, `NumericalAnalysis.ArithmeticCircuit.addPair`,
  `NumericalAnalysis.ArithmeticCircuit.subPair`, `NumericalAnalysis.ArithmeticCircuit.mulPair`,
  `NumericalAnalysis.ArithmeticCircuit.divPair`, `NumericalAnalysis.ArithmeticCircuit.smulWire`,
  `NumericalAnalysis.ArithmeticCircuit.piFin`, `NumericalAnalysis.ArithmeticCircuit.size_piFin`,
  `NumericalAnalysis.ArithmeticCircuit.eval_piFin`,
  `NumericalAnalysis.ArithmeticCircuit.depth_piFin_le`,
  `NumericalAnalysis.ArithmeticCircuit.padToSize`,
  `NumericalAnalysis.ArithmeticCircuit.size_padToSize`,
  `NumericalAnalysis.ArithmeticCircuit.eval_padToSize`,
  `NumericalAnalysis.ArithmeticCircuit.depth_padToSize`.
- **Computability, size complexity, and witnesses**:
  `NumericalAnalysis.ArithmeticCircuit.Computes`, `NumericalAnalysis.HasCircuitSize`,
  `NumericalAnalysis.HasCircuitSize.mono`, `NumericalAnalysis.hasCircuitSize_iff_exists_size_eq`,
  `NumericalAnalysis.mulPairCircuit`, `NumericalAnalysis.not_hasCircuitSize_mul_zero`,
  `NumericalAnalysis.exists_hasCircuitSize_and_not_hasCircuitSize`.
-/

public section

namespace NumericalAnalysis

private theorem fin_strong_induction_cc {n : ℕ} {P : Fin n → Prop}
    (ih : ∀ k : Fin n, (∀ j : Fin n, j.val < k.val → P j) → P k)
    (k : Fin n) : P k := by
  suffices h : ∀ (m : ℕ) (hm : m < n), P ⟨m, hm⟩ from h k.val k.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihNat =>
    intro hm
    exact ih ⟨m, hm⟩ (fun j hj ↦ ihNat j.val hj j.isLt)

/-! ### Wire and Gate Combinational Depth -/

namespace ArithmeticWire

section Depth

variable {K α γ : Type*} {k m shift : ℕ}

/-- Combinational depth of a level-`k` wire given prior gate depths `prev : Fin k → ℕ`: `0` on
constants and primary inputs, and `prev j` on gate wire `j`. -/
def depthVal (prev : Fin k → ℕ) : ArithmeticWire K α k → ℕ
  | .const _ => 0
  | .input _ => 0
  | .gate j => prev j

/-- Unfolding equation for `ArithmeticWire.depthVal`. -/
theorem depthVal_def (prev : Fin k → ℕ) (w : ArithmeticWire K α k) :
    w.depthVal prev =
      match w with | .const _ => 0 | .input _ => 0 | .gate j => prev j := by
  cases w <;> rfl

/-- Depth of a constant wire is `0`. -/
@[simp, grind =]
theorem depthVal_const (prev : Fin k → ℕ) (c : K) :
    (ArithmeticWire.const c : ArithmeticWire K α k).depthVal prev = 0 := by rfl

/-- Depth of an input wire is `0`. -/
@[simp, grind =]
theorem depthVal_input (prev : Fin k → ℕ) (x : α) :
    (ArithmeticWire.input x : ArithmeticWire K α k).depthVal prev = 0 := by rfl

/-- Depth of a gate wire `j` is `prev j`. -/
@[simp, grind =]
theorem depthVal_gate (prev : Fin k → ℕ) (j : Fin k) :
    (ArithmeticWire.gate j : ArithmeticWire K α k).depthVal prev = prev j := by rfl

/-- `depthVal` commutes with `castLE` by restricting `prev`. -/
@[simp, grind =]
theorem depthVal_castLE (h : k ≤ m) (prev : Fin m → ℕ) (w : ArithmeticWire K α k) :
    (w.castLE h).depthVal prev =
      w.depthVal (fun j ↦ prev ⟨j.val, lt_of_lt_of_le j.isLt h⟩) := by
  cases w <;> rfl

/-- `depthVal` commutes with `shiftGates` by shifting `prev`. -/
@[simp, grind =]
theorem depthVal_shiftGates (shift : ℕ) (prev : Fin (shift + k) → ℕ)
    (w : ArithmeticWire K α k) :
    (w.shiftGates shift).depthVal prev =
      w.depthVal (fun j ↦ prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩) := by
  cases w <;> rfl

/-- `depthVal` is invariant under primary input relabeling via `mapInput`. -/
@[simp, grind =]
theorem depthVal_mapInput (f : α → γ) (prev : Fin k → ℕ) (w : ArithmeticWire K α k) :
    (w.mapInput f).depthVal prev = w.depthVal prev := by
  cases w <;> rfl

/-- Depth of `w.substWire shift sub` is bounded by `w.depthVal prev₂ + d₁` whenever every
substituted wire has depth at most `d₁` under `prev` and shifted tail depths satisfy
`prev (shift + j) ≤ prev₂ j + d₁`. -/
theorem depthVal_substWire_le {sub : α → ArithmeticWire K γ (shift + k)}
    {prev : Fin (shift + k) → ℕ} {prev₂ : Fin k → ℕ} {d₁ : ℕ}
    (hsub : ∀ a, (sub a).depthVal prev ≤ d₁)
    (hprev : ∀ j : Fin k,
      prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩ ≤ prev₂ j + d₁)
    (w : ArithmeticWire K α k) :
    (w.substWire shift sub).depthVal prev ≤ w.depthVal prev₂ + d₁ := by
  cases w with
  | const _ => simp
  | input a => simpa using hsub a
  | gate j => simpa using hprev j

end Depth

end ArithmeticWire

namespace ArithmeticGate

section Depth

variable {K α γ : Type*} {k m shift : ℕ}

/-- Combinational depth of a level-`k` gate given prior gate depths `prev : Fin k → ℕ`:
`1 + max (lhs.depthVal prev) (rhs.depthVal prev)`. -/
def depthVal (prev : Fin k → ℕ) (g : ArithmeticGate K α k) : ℕ :=
  max (g.lhs.depthVal prev) (g.rhs.depthVal prev) + 1

/-- Unfolding equation for `ArithmeticGate.depthVal`. -/
theorem depthVal_def (prev : Fin k → ℕ) (g : ArithmeticGate K α k) :
    g.depthVal prev = max (g.lhs.depthVal prev) (g.rhs.depthVal prev) + 1 := by rfl

/-- Gate depth on an explicit constructor `⟨op, lhs, rhs⟩`. -/
@[simp, grind =]
theorem depthVal_mk (prev : Fin k → ℕ) (op : ArithmeticOp) (lhs rhs : ArithmeticWire K α k) :
    (ArithmeticGate.mk op lhs rhs).depthVal prev =
      max (lhs.depthVal prev) (rhs.depthVal prev) + 1 := by rfl

/-- `depthVal` commutes with `castLE` on gates. -/
@[simp, grind =]
theorem depthVal_castLE (h : k ≤ m) (prev : Fin m → ℕ) (g : ArithmeticGate K α k) :
    (g.castLE h).depthVal prev =
      g.depthVal (fun j ↦ prev ⟨j.val, lt_of_lt_of_le j.isLt h⟩) := by
  simp [depthVal_def]

/-- `depthVal` commutes with `shiftGates` on gates. -/
@[simp, grind =]
theorem depthVal_shiftGates (shift : ℕ) (prev : Fin (shift + k) → ℕ)
    (g : ArithmeticGate K α k) :
    (g.shiftGates shift).depthVal prev =
      g.depthVal (fun j ↦ prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩) := by
  simp [depthVal_def]

/-- `depthVal` is invariant under `mapInput` on gates. -/
@[simp, grind =]
theorem depthVal_mapInput (f : α → γ) (prev : Fin k → ℕ) (g : ArithmeticGate K α k) :
    (g.mapInput f).depthVal prev = g.depthVal prev := by
  simp [depthVal_def]

/-- Every gate contributes at least `1` to combinational depth. -/
theorem one_le_depthVal (prev : Fin k → ℕ) (g : ArithmeticGate K α k) :
    1 ≤ g.depthVal prev := by
  rw [depthVal_def]
  exact Nat.le_add_left 1 _

/-- Depth of `g.substGate shift sub` is bounded by `g.depthVal prev₂ + d₁` whenever every
substituted wire has depth at most `d₁` under `prev` and shifted tail depths satisfy
`prev (shift + j) ≤ prev₂ j + d₁`. -/
theorem depthVal_substGate_le {sub : α → ArithmeticWire K γ (shift + k)}
    {prev : Fin (shift + k) → ℕ} {prev₂ : Fin k → ℕ} {d₁ : ℕ}
    (hsub : ∀ a, (sub a).depthVal prev ≤ d₁)
    (hprev : ∀ j : Fin k,
      prev ⟨shift + j.val, Nat.add_lt_add_left j.isLt shift⟩ ≤ prev₂ j + d₁)
    (g : ArithmeticGate K α k) :
    (g.substGate shift sub).depthVal prev ≤ g.depthVal prev₂ + d₁ := by
  have hl := ArithmeticWire.depthVal_substWire_le hsub hprev g.lhs
  have hr := ArithmeticWire.depthVal_substWire_le hsub hprev g.rhs
  rw [depthVal_def, substGate_lhs, substGate_rhs, depthVal_def]
  omega

end Depth

end ArithmeticGate

/-! ### Circuit Combinational Depth -/

namespace ArithmeticCircuit

section Depth

variable {K α β : Type*}

/-- Combinational depth of internal gate `k : Fin C.size` in circuit `C`. -/
def gateDepth (C : ArithmeticCircuit K α β) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal
    (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by exact j.isLt

/-- Unfolding equation for `ArithmeticCircuit.gateDepth`. -/
theorem gateDepth_eq (C : ArithmeticCircuit K α β) (k : Fin C.size) :
    C.gateDepth k =
      (C.gates k).depthVal
        (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, lt_trans j.isLt k.isLt⟩) := by
  rw [gateDepth]

/-- Prefix-agreement invariance of `ArithmeticCircuit.gateDepth`: if two circuits share their
first `m` gates, their internal gate depths agree at every index `k < m`. -/
theorem gateDepth_congr_prefix {β₁ β₂ : Type*}
    {C₁ : ArithmeticCircuit K α β₁} {C₂ : ArithmeticCircuit K α β₂} {m : ℕ}
    (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, lt_of_lt_of_le hi hm₂⟩)
    (k : ℕ) (hk : k < m) :
    C₁.gateDepth ⟨k, lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateDepth ⟨k, lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rw [gateDepth_eq, gateDepth_eq, hg n hk]
    congr 1
    ext j
    exact ih j.val j.isLt (lt_trans j.isLt hk)

/-- Combinational depth of a level-`k` wire `w` (`k ≤ C.size`) within circuit `C`. -/
def wireDepth (C : ArithmeticCircuit K α β) {k : ℕ} (hk : k ≤ C.size)
    (w : ArithmeticWire K α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)

/-- Unfolding equation for `ArithmeticCircuit.wireDepth`. -/
theorem wireDepth_def (C : ArithmeticCircuit K α β) {k : ℕ} (hk : k ≤ C.size)
    (w : ArithmeticWire K α k) :
    C.wireDepth hk w =
      w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
  rfl

/-- `wireDepth` on a constant wire is `0`. -/
@[simp, grind =]
theorem wireDepth_const (C : ArithmeticCircuit K α β) {k : ℕ} (hk : k ≤ C.size) (c : K) :
    C.wireDepth hk (.const c) = 0 := by rfl

/-- `wireDepth` on an input wire is `0`. -/
@[simp, grind =]
theorem wireDepth_input (C : ArithmeticCircuit K α β) {k : ℕ} (hk : k ≤ C.size) (x : α) :
    C.wireDepth hk (.input x) = 0 := by rfl

/-- `wireDepth` on a gate wire `j` equals `C.gateDepth j`. -/
@[simp, grind =]
theorem wireDepth_gate (C : ArithmeticCircuit K α β) {k : ℕ} (hk : k ≤ C.size) (j : Fin k) :
    C.wireDepth hk (.gate j) = C.gateDepth ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by rfl

/-- `wireDepth` is invariant under weakening the level bound via `castLE`. -/
@[simp, grind =]
theorem wireDepth_castLE (C : ArithmeticCircuit K α β) {k m : ℕ} (h : k ≤ m)
    (hm : m ≤ C.size) (w : ArithmeticWire K α k) :
    C.wireDepth hm (w.castLE h) = C.wireDepth (le_trans h hm) w := by
  simp [wireDepth_def]

/-- Prefix-agreement invariance of `ArithmeticCircuit.wireDepth`. -/
theorem wireDepth_congr_prefix {β₁ β₂ : Type*}
    {C₁ : ArithmeticCircuit K α β₁} {C₂ : ArithmeticCircuit K α β₂} {m : ℕ}
    (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, lt_of_lt_of_le hi hm₂⟩)
    {k : ℕ} (hk : k ≤ m) (w : ArithmeticWire K α k) :
    C₁.wireDepth (le_trans hk hm₁) w = C₂.wireDepth (le_trans hk hm₂) w := by
  rw [wireDepth_def, wireDepth_def]
  congr 1
  ext j
  exact gateDepth_congr_prefix hm₁ hm₂ hg j.val (lt_of_lt_of_le j.isLt hk)

/-- Combinational depth of multi-output circuit `C`, defined as the supremum of output wire
depths over all `b : β` (defaulting to `0` when `β` is empty). -/
noncomputable def depth (C : ArithmeticCircuit K α β) : ℕ :=
  ⨆ b : β, C.wireDepth le_rfl (C.outputs b)

/-- Unfolding equation for `ArithmeticCircuit.depth`. -/
theorem depth_def (C : ArithmeticCircuit K α β) :
    C.depth = ⨆ b : β, C.wireDepth le_rfl (C.outputs b) := by rfl

/-- Every internal gate of `C` has combinational depth at least `1`. -/
theorem one_le_gateDepth (C : ArithmeticCircuit K α β) (k : Fin C.size) :
    1 ≤ C.gateDepth k := by
  rw [gateDepth_eq]
  exact ArithmeticGate.one_le_depthVal _ _

/-- Gate `k` in a topologically ordered circuit has depth at most `k.val + 1`. -/
theorem gateDepth_le_val_add_one (C : ArithmeticCircuit K α β) (k : Fin C.size) :
    C.gateDepth k ≤ k.val + 1 := by
  induction k using fin_strong_induction_cc with
  | ih k ih =>
    have hwire : ∀ w : ArithmeticWire K α k.val,
        w.depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, lt_trans j.isLt k.isLt⟩) ≤ k.val := by
      intro w
      cases w with
      | const _ => exact Nat.zero_le _
      | input _ => exact Nat.zero_le _
      | gate j =>
        simp only [ArithmeticWire.depthVal_gate]
        have hj : C.gateDepth ⟨j.val, lt_trans j.isLt k.isLt⟩ ≤ j.val + 1 :=
          ih ⟨j.val, lt_trans j.isLt k.isLt⟩ j.isLt
        exact le_trans hj j.isLt
    rw [gateDepth_eq, ArithmeticGate.depthVal_def]
    exact Nat.add_le_add_right (max_le (hwire (C.gates k).lhs) (hwire (C.gates k).rhs)) 1

/-- Any level-`k` wire in `C` has combinational depth at most `k`. -/
theorem wireDepth_le (C : ArithmeticCircuit K α β) {k : ℕ} (hk : k ≤ C.size)
    (w : ArithmeticWire K α k) : C.wireDepth hk w ≤ k := by
  cases w with
  | const _ => simp
  | input _ => simp
  | gate j =>
    rw [wireDepth_gate]
    exact le_trans (C.gateDepth_le_val_add_one ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) j.isLt

/-- Every output wire of `C` has depth at most `C.depth`. -/
theorem wireDepth_output_le_depth (C : ArithmeticCircuit K α β) (b : β) :
    C.wireDepth le_rfl (C.outputs b) ≤ C.depth :=
  le_ciSup ⟨C.size, Set.forall_mem_range.mpr fun x ↦ C.wireDepth_le le_rfl (C.outputs x)⟩ b

/-- A circuit has depth at most `d` if and only if every output wire has depth at most `d`. -/
theorem depth_le_iff {C : ArithmeticCircuit K α β} {d : ℕ} :
    C.depth ≤ d ↔ ∀ b, C.wireDepth le_rfl (C.outputs b) ≤ d :=
  ⟨fun h b ↦ le_trans (C.wireDepth_output_le_depth b) h, fun h ↦ ciSup_le' h⟩

/-- The combinational depth of any straight-line circuit never exceeds its gate size. -/
theorem depth_le_size (C : ArithmeticCircuit K α β) : C.depth ≤ C.size :=
  depth_le_iff.mpr fun b ↦ C.wireDepth_le le_rfl (C.outputs b)

/-- Every circuit of gate size `0` has combinational depth `0`. -/
theorem depth_eq_zero_of_size_eq_zero {C : ArithmeticCircuit K α β} (h : C.size = 0) :
    C.depth = 0 := by
  have hle := C.depth_le_size
  omega

end Depth

/-! ### Depth Bounds for Core Circuit Combinators -/

section CoreCombinatorDepth

variable {K α α' β β₁ β₂ γ : Type*}

/-- Identity circuit has combinational depth `0`. -/
@[simp, grind =]
theorem depth_id (K α : Type*) : (ArithmeticCircuit.id K α).depth = 0 :=
  depth_eq_zero_of_size_eq_zero (id_size K α)

/-- Zero-gate `wireMap` circuit has combinational depth `0`. -/
@[simp, grind =]
theorem depth_wireMap (K α β : Type*) (f : β → K ⊕ α) :
    (ArithmeticCircuit.wireMap K α β f).depth = 0 :=
  depth_eq_zero_of_size_eq_zero (wireMap_size K α β f)

/-- Internal gate depths are invariant under primary input relabeling via `mapInput`. -/
@[simp, grind =]
theorem gateDepth_mapInput (C : ArithmeticCircuit K α β) (f : α → α')
    (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gateDepth k = C.gateDepth (k.cast (mapInput_size C f)) := by
  induction k using fin_strong_induction_cc with
  | ih k ih =>
    rw [gateDepth_eq, gateDepth_eq]
    change ((C.gates (k.cast (mapInput_size C f))).mapInput f).depthVal _ = _
    rw [ArithmeticGate.depthVal_mapInput]
    congr 1
    ext j
    exact ih ⟨j.val, lt_trans j.isLt k.isLt⟩ j.isLt

/-- `mapInput` preserves combinational circuit depth identically. -/
@[simp, grind =]
theorem depth_mapInput (C : ArithmeticCircuit K α β) (f : α → α') :
    (C.mapInput f).depth = C.depth := by
  have hw : ∀ b, (C.mapInput f).wireDepth le_rfl ((C.mapInput f).outputs b) =
      C.wireDepth le_rfl (C.outputs b) := fun b ↦ by
    cases h : C.outputs b with
    | const c =>
      have ho : (C.mapInput f).outputs b = .const c := by
        change (C.outputs b).mapInput f = .const c
        rw [h]; rfl
      rw [ho, wireDepth_const, wireDepth_const]
    | input a =>
      have ho : (C.mapInput f).outputs b = .input (f a) := by
        change (C.outputs b).mapInput f = .input (f a)
        rw [h]; rfl
      rw [ho, wireDepth_input, wireDepth_input]
    | gate j =>
      have ho : (C.mapInput f).outputs b =
          .gate ⟨j.val, by rw [mapInput_size]; exact j.isLt⟩ := by
        change (C.outputs b).mapInput f = _
        rw [h]; rfl
      rw [ho, wireDepth_gate, wireDepth_gate, gateDepth_mapInput]
      rfl
  simp only [depth_def, hw]

/-- Output reindexing via `reindexOutput` never increases combinational depth. -/
theorem depth_reindexOutput_le (C : ArithmeticCircuit K α β) (g : γ → β) :
    (C.reindexOutput g).depth ≤ C.depth := by
  refine depth_le_iff.mpr fun x ↦ ?_
  have hwire : (C.reindexOutput g).wireDepth le_rfl ((C.reindexOutput g).outputs x) =
      C.wireDepth le_rfl (C.outputs (g x)) :=
    wireDepth_congr_prefix (C₁ := C.reindexOutput g) (C₂ := C)
      (by rw [reindexOutput_size]) le_rfl (fun _ _ ↦ rfl) le_rfl (C.outputs (g x))
  rw [hwire]
  exact C.wireDepth_output_le_depth (g x)

private lemma gates_prod_lt (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (k : Fin (C₁.prod C₂).size) (hk : k.val < C₁.size) :
    (C₁.prod C₂).gates k = C₁.gates ⟨k.val, hk⟩ :=
  dite_eq_left hk

private lemma prod_gate_right_depthVal (C₁ : ArithmeticCircuit K α β₁)
    (C₂ : ArithmeticCircuit K α β₂) {n : ℕ} (prev : Fin n → ℕ)
    {m₁ m₂ : Fin C₂.size} (hm : m₁.val = m₂.val)
    (h₁ : C₁.size + m₁.val ≤ n) (h₂ : C₁.size + m₂.val ≤ n) :
    (ArithmeticGate.castLE h₁ ((C₂.gates m₁).shiftGates C₁.size)).depthVal prev =
      (ArithmeticGate.castLE h₂ ((C₂.gates m₂).shiftGates C₁.size)).depthVal prev := by
  obtain rfl : m₁ = m₂ := Fin.ext hm
  rfl

private lemma gates_prod_add_depthVal (C₁ : ArithmeticCircuit K α β₁)
    (C₂ : ArithmeticCircuit K α β₂) (m : ℕ) (hm : m < C₂.size)
    (prev : Fin (C₁.size + m) → ℕ) :
    ((C₁.prod C₂).gates ⟨C₁.size + m, by rw [prod_size]; omega⟩).depthVal prev =
      ((C₂.gates ⟨m, hm⟩).shiftGates C₁.size).depthVal prev := by
  have hnot : ¬ (C₁.size + m < C₁.size) := by omega
  let m' : Fin C₂.size :=
    ⟨C₁.size + m - C₁.size,
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Nat.add_lt_add_left hm C₁.size)⟩
  have hgate :
      (C₁.prod C₂).gates ⟨C₁.size + m, by rw [prod_size]; omega⟩ =
        ArithmeticGate.castLE (k := C₁.size + m'.val) (m := C₁.size + m)
          (le_of_eq (Nat.add_sub_cancel' (Nat.le_of_not_lt hnot)))
          ((C₂.gates m').shiftGates C₁.size) :=
    dite_eq_right hnot
  have hsub : m'.val = (⟨m, hm⟩ : Fin C₂.size).val := Nat.add_sub_cancel_left C₁.size m
  rw [hgate, prod_gate_right_depthVal C₁ C₂ prev hsub _ le_rfl, ArithmeticGate.depthVal_castLE]

private lemma gateDepth_prod_left (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (i : Fin C₁.size) :
    (C₁.prod C₂).gateDepth ⟨i.val, by rw [prod_size]; omega⟩ = C₁.gateDepth i :=
  gateDepth_congr_prefix (by rw [prod_size]; omega : C₁.size ≤ (C₁.prod C₂).size) le_rfl
    (fun m hm ↦ gates_prod_lt C₁ C₂ ⟨m, by rw [prod_size]; omega⟩ hm) i.val i.isLt

private lemma gateDepth_prod_right (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂)
    (i : Fin C₂.size) :
    (C₁.prod C₂).gateDepth ⟨C₁.size + i.val, by rw [prod_size]; omega⟩ = C₂.gateDepth i := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rw [gateDepth_eq, gateDepth_eq, gates_prod_add_depthVal C₁ C₂ m hn,
      ArithmeticGate.depthVal_shiftGates]
    congr 1
    ext j
    exact ih j.val j.isLt (lt_trans j.isLt hn)

/-- Combinational depth of parallel product `C₁.prod C₂` is at most `max C₁.depth C₂.depth`. -/
theorem depth_prod_le (C₁ : ArithmeticCircuit K α β₁) (C₂ : ArithmeticCircuit K α β₂) :
    (C₁.prod C₂).depth ≤ max C₁.depth C₂.depth := by
  refine depth_le_iff.mpr fun s ↦ ?_
  rcases s with b₁ | b₂
  · have hw : (C₁.prod C₂).wireDepth le_rfl ((C₁.prod C₂).outputs (.inl b₁)) =
        C₁.wireDepth le_rfl (C₁.outputs b₁) := by
      cases h : C₁.outputs b₁ with
      | const c =>
        have ho : (C₁.prod C₂).outputs (.inl b₁) = .const c := by
          change (C₁.outputs b₁).castLE _ = .const c
          rw [h]; rfl
        rw [ho, wireDepth_const, wireDepth_const]
      | input a =>
        have ho : (C₁.prod C₂).outputs (.inl b₁) = .input a := by
          change (C₁.outputs b₁).castLE _ = .input a
          rw [h]; rfl
        rw [ho, wireDepth_input, wireDepth_input]
      | gate j =>
        have ho : (C₁.prod C₂).outputs (.inl b₁) =
            .gate ⟨j.val, by rw [prod_size]; omega⟩ := by
          change (C₁.outputs b₁).castLE _ = _
          rw [h]; rfl
        rw [ho, wireDepth_gate, wireDepth_gate, gateDepth_prod_left]
    rw [hw]
    exact le_trans (C₁.wireDepth_output_le_depth b₁) (le_max_left _ _)
  · have hw : (C₁.prod C₂).wireDepth le_rfl ((C₁.prod C₂).outputs (.inr b₂)) =
        C₂.wireDepth le_rfl (C₂.outputs b₂) := by
      cases h : C₂.outputs b₂ with
      | const c =>
        have ho : (C₁.prod C₂).outputs (.inr b₂) = .const c := by
          change (C₂.outputs b₂).shiftGates C₁.size = .const c
          rw [h]; rfl
        rw [ho, wireDepth_const, wireDepth_const]
      | input a =>
        have ho : (C₁.prod C₂).outputs (.inr b₂) = .input a := by
          change (C₂.outputs b₂).shiftGates C₁.size = .input a
          rw [h]; rfl
        rw [ho, wireDepth_input, wireDepth_input]
      | gate j =>
        have ho : (C₁.prod C₂).outputs (.inr b₂) =
            .gate ⟨C₁.size + j.val, by rw [prod_size]; omega⟩ := by
          change (C₂.outputs b₂).shiftGates C₁.size = _
          rw [h]; rfl
        rw [ho, wireDepth_gate, wireDepth_gate, gateDepth_prod_right]
    rw [hw]
    exact le_trans (C₂.wireDepth_output_le_depth b₂) (le_max_right _ _)

private lemma gates_comp_lt (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (k : Fin (C₂.comp C₁).size) (hk : k.val < C₁.size) :
    (C₂.comp C₁).gates k = C₁.gates ⟨k.val, hk⟩ :=
  dite_eq_left hk

private lemma comp_gate_right_depthVal (C₂ : ArithmeticCircuit K β γ)
    (C₁ : ArithmeticCircuit K α β) {n : ℕ} (prev : Fin n → ℕ)
    {m₁ m₂ : Fin C₂.size} (hm : m₁.val = m₂.val)
    (h₁ : C₁.size + m₁.val ≤ n) (h₂ : C₁.size + m₂.val ≤ n) :
    (ArithmeticGate.castLE h₁ ((C₂.gates m₁).substGate C₁.size
        (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m₁.val)))).depthVal prev =
      (ArithmeticGate.castLE h₂ ((C₂.gates m₂).substGate C₁.size
        (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m₂.val)))).depthVal prev := by
  obtain rfl : m₁ = m₂ := Fin.ext hm
  rfl

private lemma gates_comp_add_depthVal (C₂ : ArithmeticCircuit K β γ)
    (C₁ : ArithmeticCircuit K α β) (m : ℕ) (hm : m < C₂.size)
    (prev : Fin (C₁.size + m) → ℕ) :
    ((C₂.comp C₁).gates ⟨C₁.size + m, by rw [comp_size]; omega⟩).depthVal prev =
      ((C₂.gates ⟨m, hm⟩).substGate C₁.size
        (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m))).depthVal prev := by
  have hnot : ¬ (C₁.size + m < C₁.size) := by omega
  let m' : Fin C₂.size :=
    ⟨C₁.size + m - C₁.size,
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Nat.add_lt_add_left hm C₁.size)⟩
  have hgate :
      (C₂.comp C₁).gates ⟨C₁.size + m, by rw [comp_size]; omega⟩ =
        ArithmeticGate.castLE (k := C₁.size + m'.val) (m := C₁.size + m)
          (le_of_eq (Nat.add_sub_cancel' (Nat.le_of_not_lt hnot)))
          ((C₂.gates m').substGate C₁.size
            (fun b ↦ (C₁.outputs b).castLE (Nat.le_add_right C₁.size m'.val))) :=
    dite_eq_right hnot
  have hsub : m'.val = (⟨m, hm⟩ : Fin C₂.size).val := Nat.add_sub_cancel_left C₁.size m
  rw [hgate, comp_gate_right_depthVal C₂ C₁ prev hsub _ le_rfl, ArithmeticGate.depthVal_castLE]

private lemma gateDepth_comp_left (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (i : Fin C₁.size) :
    (C₂.comp C₁).gateDepth ⟨i.val, by rw [comp_size]; omega⟩ = C₁.gateDepth i :=
  gateDepth_congr_prefix (by rw [comp_size]; omega : C₁.size ≤ (C₂.comp C₁).size) le_rfl
    (fun m hm ↦ gates_comp_lt C₂ C₁ ⟨m, by rw [comp_size]; omega⟩ hm) i.val i.isLt

private lemma depthVal_outputs_comp_le (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    {k : ℕ} (hk : C₁.size + k ≤ (C₂.comp C₁).size) (b : β) :
    ((C₁.outputs b).castLE (Nat.le_add_right C₁.size k)).depthVal
      (fun j : Fin (C₁.size + k) ↦
        (C₂.comp C₁).gateDepth ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) ≤ C₁.depth := by
  rw [ArithmeticWire.depthVal_castLE]
  have hwire : (C₁.outputs b).depthVal
      (fun j : Fin C₁.size ↦ (C₂.comp C₁).gateDepth
        ⟨j.val, lt_of_lt_of_le (lt_of_lt_of_le j.isLt (Nat.le_add_right C₁.size k)) hk⟩) =
      C₁.wireDepth le_rfl (C₁.outputs b) := by
    rw [wireDepth_def]
    congr 1
    ext j
    exact gateDepth_comp_left C₂ C₁ j
  rw [hwire]
  exact C₁.wireDepth_output_le_depth b

private lemma gateDepth_comp_right_le (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β)
    (i : Fin C₂.size) :
    (C₂.comp C₁).gateDepth ⟨C₁.size + i.val, by rw [comp_size]; omega⟩ ≤
      C₂.gateDepth i + C₁.depth := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rw [gateDepth_eq, gateDepth_eq, gates_comp_add_depthVal C₂ C₁ m hn]
    exact ArithmeticGate.depthVal_substGate_le (k := m)
      (fun b ↦ depthVal_outputs_comp_le C₂ C₁ (k := m) (by rw [comp_size]; omega) b)
      (fun j ↦ ih j.val j.isLt (lt_trans j.isLt hn)) (C₂.gates ⟨m, hn⟩)

/-- Combinational depth of sequential composition `C₂.comp C₁` is at most
`C₂.depth + C₁.depth`. -/
theorem depth_comp_le (C₂ : ArithmeticCircuit K β γ) (C₁ : ArithmeticCircuit K α β) :
    (C₂.comp C₁).depth ≤ C₂.depth + C₁.depth := by
  refine depth_le_iff.mpr fun g ↦ ?_
  cases h : C₂.outputs g with
  | const c =>
    have ho : (C₂.comp C₁).outputs g = .const c := by
      change (C₂.outputs g).substWire _ _ = .const c
      rw [h]; rfl
    rw [ho, wireDepth_const]
    exact Nat.zero_le _
  | input b =>
    have ho : (C₂.comp C₁).outputs g =
        (C₁.outputs b).castLE (by rw [comp_size]; exact Nat.le_add_right C₁.size C₂.size) := by
      change (C₂.outputs g).substWire _ _ = _
      rw [h]; rfl
    rw [ho, wireDepth_castLE]
    have hcongr : (C₂.comp C₁).wireDepth (by rw [comp_size]; exact Nat.le_add_right _ _)
        (C₁.outputs b) = C₁.wireDepth le_rfl (C₁.outputs b) :=
      wireDepth_congr_prefix (C₁ := C₂.comp C₁) (C₂ := C₁)
        (by rw [comp_size]; exact Nat.le_add_right _ _) le_rfl
        (fun i hi ↦ gates_comp_lt C₂ C₁ ⟨i, by rw [comp_size]; omega⟩ hi) le_rfl (C₁.outputs b)
    rw [hcongr]
    exact le_trans (C₁.wireDepth_output_le_depth b) (Nat.le_add_left _ _)
  | gate j =>
    have ho : (C₂.comp C₁).outputs g =
        .gate ⟨C₁.size + j.val, by rw [comp_size]; omega⟩ := by
      change (C₂.outputs g).substWire _ _ = _
      rw [h]; rfl
    rw [ho, wireDepth_gate]
    refine le_trans (gateDepth_comp_right_le C₂ C₁ j) ?_
    have hw : C₂.gateDepth j = C₂.wireDepth le_rfl (C₂.outputs g) := by
      rw [h, wireDepth_gate]
    rw [hw]
    exact Nat.add_le_add_right (C₂.wireDepth_output_le_depth g) C₁.depth

/-- Combinational depth of `finPi m C` never exceeds the supremum of component depths. -/
theorem depth_finPi_le (m : ℕ) (C : Fin m → ArithmeticCircuit K α β) :
    (finPi m C).depth ≤ Finset.univ.sup (fun i ↦ (C i).depth) := by
  induction m with
  | zero =>
    rw [depth_eq_zero_of_size_eq_zero (finPi_size 0 C ▸ Fin.sum_univ_zero _)]
    exact Nat.zero_le _
  | succ m ih =>
    have hsucc : finPi (m + 1) C =
        ((finPi m (fun i ↦ C i.castSucc)).prod (C (Fin.last m))).reindexOutput
          (fun ⟨i, b⟩ ↦ Fin.lastCases (.inr b) (fun j ↦ .inl (j, b)) i) := rfl
    rw [hsucc]
    refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
    refine max_le (le_trans (ih _) (Finset.sup_le fun j _ ↦ ?_)) ?_
    · exact Finset.le_sup (f := fun i ↦ (C i).depth) (Finset.mem_univ j.castSucc)
    · exact Finset.le_sup (f := fun i ↦ (C i).depth) (Finset.mem_univ (Fin.last m))

end CoreCombinatorDepth

/-! ### Zero-Gate, Single-Gate, Dependent Product, and Padding Combinators -/

section Combinators

variable {K α β : Type*}

/-- Constant circuit of size `0` and depth `0` outputting `v b` on `b : β`. -/
def const (v : β → K) : ArithmeticCircuit K α β where
  size := 0
  gates k := Fin.elim0 k
  outputs b := .const (v b)

/-- Unfolding equation for `ArithmeticCircuit.const`. -/
theorem const_def (v : β → K) :
    (const v : ArithmeticCircuit K α β) = ⟨0, fun k ↦ Fin.elim0 k, fun b ↦ .const (v b)⟩ := by
  rfl

/-- `const v` has gate size `0`. -/
@[simp, grind =]
theorem size_const (v : β → K) : (const v : ArithmeticCircuit K α β).size = 0 := by rfl

/-- `const v` has combinational depth `0`. -/
@[simp, grind =]
theorem depth_const (v : β → K) : (const v : ArithmeticCircuit K α β).depth = 0 :=
  depth_eq_zero_of_size_eq_zero (size_const v)

/-- Evaluating `const v` yields `v`. -/
@[simp, grind =]
theorem eval_const [Field K] (v : β → K) (env : α → K) :
    (const v : ArithmeticCircuit K α β).eval env = v := by rfl

/-- Zero-gate projection circuit routing each output `b : β` directly to input `f b : α`. -/
def proj (f : β → α) : ArithmeticCircuit K α β :=
  wireMap K α β (fun b ↦ .inr (f b))

/-- Unfolding equation for `ArithmeticCircuit.proj`. -/
theorem proj_def (f : β → α) :
    (proj f : ArithmeticCircuit K α β) = wireMap K α β (fun b ↦ .inr (f b)) := by rfl

/-- `proj f` has gate size `0`. -/
@[simp, grind =]
theorem size_proj (f : β → α) : (proj f : ArithmeticCircuit K α β).size = 0 := by rfl

/-- `proj f` has combinational depth `0`. -/
@[simp, grind =]
theorem depth_proj (f : β → α) : (proj f : ArithmeticCircuit K α β).depth = 0 :=
  depth_eq_zero_of_size_eq_zero (size_proj f)

/-- Evaluating `proj f` under `env` yields `env ∘ f`. -/
@[simp, grind =]
theorem eval_proj [Field K] (f : β → α) (env : α → K) :
    (proj f : ArithmeticCircuit K α β).eval env = env ∘ f := by rfl

/-- Wraps a single level-`0` arithmetic gate `g : ArithmeticGate K α 0` as a size-`1`, depth-`1`
single-output circuit. -/
def singleGate (g : ArithmeticGate K α 0) : ArithmeticCircuit K α Unit where
  size := 1
  gates k := g.castLE (Nat.zero_le k.val)
  outputs _ := .gate 0

/-- Unfolding equation for `ArithmeticCircuit.singleGate`. -/
theorem singleGate_def (g : ArithmeticGate K α 0) :
    singleGate g = ⟨1, fun k ↦ g.castLE (Nat.zero_le k.val), fun _ ↦ .gate 0⟩ := by rfl

/-- `singleGate g` has gate size `1`. -/
@[simp, grind =]
theorem size_singleGate (g : ArithmeticGate K α 0) : (singleGate g).size = 1 := by rfl

/-- `singleGate g` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_singleGate (g : ArithmeticGate K α 0) : (singleGate g).depth = 1 := by
  have hzero : ∀ (w : ArithmeticWire K α 0) (p : Fin 0 → ℕ), w.depthVal p = 0 := fun w p ↦ by
    cases w with | const _ => rfl | input _ => rfl | gate j => exact Fin.elim0 j
  have hg : (singleGate g).gateDepth ⟨0, Nat.zero_lt_one⟩ = 1 := by
    rw [gateDepth_eq]
    change (g.castLE (Nat.zero_le 0)).depthVal _ = 1
    rw [ArithmeticGate.depthVal_castLE, ArithmeticGate.depthVal_def, hzero, hzero]
    simp
  have hdepth : ∀ b : Unit, (singleGate g).wireDepth le_rfl ((singleGate g).outputs b) = 1 :=
    fun _ ↦ by simpa [wireDepth_def, singleGate] using hg
  rw [depth_def]
  simp_rw [hdepth]
  exact ciSup_const

/-- Evaluating `singleGate g` yields `fun _ ↦ g.evalVal env Fin.elim0`. -/
@[simp, grind =]
theorem eval_singleGate [Field K] (g : ArithmeticGate K α 0) (env : α → K) :
    (singleGate g).eval env = fun _ ↦ g.evalVal env Fin.elim0 := by
  ext _
  rw [eval_def, wireVal_def]
  dsimp only [singleGate]
  rw [ArithmeticWire.evalVal_gate, gateVal_eq]
  change (g.castLE (Nat.zero_le 0)).evalVal env _ = g.evalVal env Fin.elim0
  rw [ArithmeticGate.evalVal_castLE]
  congr 1
  ext j
  exact Fin.elim0 j

/-- Size-`1`, depth-`1` binary addition gadget on `Unit ⊕ Unit`. -/
def addPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit :=
  singleGate ⟨.add, .input (.inl ()), .input (.inr ())⟩

/-- Unfolding equation for `ArithmeticCircuit.addPair`. -/
theorem addPair_def :
    (addPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit) =
      singleGate ⟨.add, .input (.inl ()), .input (.inr ())⟩ := by rfl

/-- `addPair` has gate size `1`. -/
@[simp, grind =]
theorem size_addPair : (addPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).size = 1 := by rfl

/-- `addPair` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_addPair : (addPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).depth = 1 :=
  depth_singleGate _

/-- Evaluating `addPair` computes `env (.inl ()) + env (.inr ())`. -/
@[simp, grind =]
theorem eval_addPair [Field K] (env : Unit ⊕ Unit → K) :
    (addPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).eval env =
      fun _ ↦ env (.inl ()) + env (.inr ()) :=
  eval_singleGate _ env

/-- Size-`1`, depth-`1` native binary subtraction gadget on `Unit ⊕ Unit` using
`ArithmeticOp.sub`. -/
def subPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit :=
  singleGate ⟨.sub, .input (.inl ()), .input (.inr ())⟩

/-- Unfolding equation for `ArithmeticCircuit.subPair`. -/
theorem subPair_def :
    (subPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit) =
      singleGate ⟨.sub, .input (.inl ()), .input (.inr ())⟩ := by rfl

/-- `subPair` has gate size `1`. -/
@[simp, grind =]
theorem size_subPair : (subPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).size = 1 := by rfl

/-- `subPair` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_subPair : (subPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).depth = 1 :=
  depth_singleGate _

/-- Evaluating `subPair` computes `env (.inl ()) - env (.inr ())`. -/
@[simp, grind =]
theorem eval_subPair [Field K] (env : Unit ⊕ Unit → K) :
    (subPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).eval env =
      fun _ ↦ env (.inl ()) - env (.inr ()) :=
  eval_singleGate _ env

/-- Size-`1`, depth-`1` binary multiplication gadget on `Unit ⊕ Unit`. -/
def mulPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit :=
  singleGate ⟨.mul, .input (.inl ()), .input (.inr ())⟩

/-- Unfolding equation for `ArithmeticCircuit.mulPair`. -/
theorem mulPair_def :
    (mulPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit) =
      singleGate ⟨.mul, .input (.inl ()), .input (.inr ())⟩ := by rfl

/-- `mulPair` has gate size `1`. -/
@[simp, grind =]
theorem size_mulPair : (mulPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).size = 1 := by rfl

/-- `mulPair` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_mulPair : (mulPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).depth = 1 :=
  depth_singleGate _

/-- Evaluating `mulPair` computes `env (.inl ()) * env (.inr ())`. -/
@[simp, grind =]
theorem eval_mulPair [Field K] (env : Unit ⊕ Unit → K) :
    (mulPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).eval env =
      fun _ ↦ env (.inl ()) * env (.inr ()) :=
  eval_singleGate _ env

/-- Size-`1`, depth-`1` binary division gadget on `Unit ⊕ Unit`. -/
def divPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit :=
  singleGate ⟨.div, .input (.inl ()), .input (.inr ())⟩

/-- Unfolding equation for `ArithmeticCircuit.divPair`. -/
theorem divPair_def :
    (divPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit) =
      singleGate ⟨.div, .input (.inl ()), .input (.inr ())⟩ := by rfl

/-- `divPair` has gate size `1`. -/
@[simp, grind =]
theorem size_divPair : (divPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).size = 1 := by rfl

/-- `divPair` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_divPair : (divPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).depth = 1 :=
  depth_singleGate _

/-- Evaluating `divPair` computes `env (.inl ()) / env (.inr ())`. -/
@[simp, grind =]
theorem eval_divPair [Field K] (env : Unit ⊕ Unit → K) :
    (divPair : ArithmeticCircuit K (Unit ⊕ Unit) Unit).eval env =
      fun _ ↦ env (.inl ()) / env (.inr ()) :=
  eval_singleGate _ env

/-- Size-`1`, depth-`1` scalar multiplication gadget scaling a single input wire by `c : K`. -/
def smulWire (c : K) : ArithmeticCircuit K Unit Unit :=
  singleGate ⟨.mul, .const c, .input ()⟩

/-- Unfolding equation for `ArithmeticCircuit.smulWire`. -/
theorem smulWire_def (c : K) :
    (smulWire c : ArithmeticCircuit K Unit Unit) = singleGate ⟨.mul, .const c, .input ()⟩ := by
  rfl

/-- `smulWire c` has gate size `1`. -/
@[simp, grind =]
theorem size_smulWire (c : K) : (smulWire c : ArithmeticCircuit K Unit Unit).size = 1 := by rfl

/-- `smulWire c` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_smulWire (c : K) : (smulWire c : ArithmeticCircuit K Unit Unit).depth = 1 :=
  depth_singleGate _

/-- Evaluating `smulWire c` computes `fun _ ↦ c * env ()`. -/
@[simp, grind =]
theorem eval_smulWire [Field K] (c : K) (env : Unit → K) :
    (smulWire c : ArithmeticCircuit K Unit Unit).eval env = fun _ ↦ c * env () :=
  eval_singleGate _ env

/-- Iterated parallel product of a dependent family `C : (i : Fin m) → ArithmeticCircuit K α (β i)`
sharing inputs `α`, with dependent sigma output `Σ i : Fin m, β i`. -/
def piFin : {m : ℕ} → {β : Fin m → Type*} →
    ((i : Fin m) → ArithmeticCircuit K α (β i)) →
    ArithmeticCircuit K α (Σ i : Fin m, β i)
  | 0, _, _ => ⟨0, fun k ↦ Fin.elim0 k, fun p ↦ Fin.elim0 p.1⟩
  | m + 1, β, C =>
    ((piFin (fun i ↦ C i.castSucc)).prod (C (Fin.last m))).reindexOutput fun p ↦
      Fin.lastCases (motive := fun i ↦ β i → (Σ j : Fin m, β j.castSucc) ⊕ β (Fin.last m))
        (fun b ↦ Sum.inr b) (fun j b ↦ Sum.inl ⟨j, b⟩) p.1 p.2

/-- Base equation for `ArithmeticCircuit.piFin` at `m = 0`. -/
theorem piFin_zero {β : Fin 0 → Type*} (C : (i : Fin 0) → ArithmeticCircuit K α (β i)) :
    piFin C = ⟨0, fun k ↦ Fin.elim0 k, fun p ↦ Fin.elim0 p.1⟩ := by rfl

/-- Recursive step equation for `ArithmeticCircuit.piFin` at `m + 1`. -/
theorem piFin_succ {m : ℕ} {β : Fin (m + 1) → Type*}
    (C : (i : Fin (m + 1)) → ArithmeticCircuit K α (β i)) :
    piFin C = ((piFin (fun i ↦ C i.castSucc)).prod (C (Fin.last m))).reindexOutput fun p ↦
      Fin.lastCases (motive := fun i ↦ β i → (Σ j : Fin m, β j.castSucc) ⊕ β (Fin.last m))
        (fun b ↦ Sum.inr b) (fun j b ↦ Sum.inl ⟨j, b⟩) p.1 p.2 := by
  rfl

/-- Exact gate size of `piFin C` equals `∑ i, (C i).size`. -/
@[simp, grind =]
theorem size_piFin {m : ℕ} {β : Fin m → Type*}
    (C : (i : Fin m) → ArithmeticCircuit K α (β i)) :
    (piFin C).size = ∑ i, (C i).size := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [piFin_succ, reindexOutput_size, prod_size, Fin.sum_univ_castSucc, ih]

/-- Exact evaluation of `piFin C` at dependent index `p : Σ i : Fin m, β i`. -/
@[simp, grind =]
theorem eval_piFin [Field K] {m : ℕ} {β : Fin m → Type*}
    (C : (i : Fin m) → ArithmeticCircuit K α (β i)) (env : α → K)
    (p : Σ i : Fin m, β i) :
    (piFin C).eval env p = (C p.1).eval env p.2 := by
  induction m with
  | zero => exact Fin.elim0 p.1
  | succ m ih =>
    obtain ⟨i, b⟩ := p
    rw [piFin_succ, eval_reindexOutput]
    induction i using Fin.lastCases with
    | last => simp [Fin.lastCases_last]
    | cast j => simp [Fin.lastCases_castSucc, ih]

/-- Combinational depth of `piFin C` never exceeds the supremum of component depths. -/
theorem depth_piFin_le {m : ℕ} {β : Fin m → Type*}
    (C : (i : Fin m) → ArithmeticCircuit K α (β i)) :
    (piFin C).depth ≤ Finset.univ.sup (fun i ↦ (C i).depth) := by
  induction m with
  | zero =>
    rw [piFin_zero]
    rw [depth_eq_zero_of_size_eq_zero (by rfl)]
    exact Nat.zero_le _
  | succ m ih =>
    rw [piFin_succ]
    refine le_trans (depth_reindexOutput_le _ _) (le_trans (depth_prod_le _ _) ?_)
    refine max_le (le_trans (ih _) (Finset.sup_le fun j _ ↦ ?_)) ?_
    · exact Finset.le_sup (f := fun i ↦ (C i).depth) (Finset.mem_univ j.castSucc)
    · exact Finset.le_sup (f := fun i ↦ (C i).depth) (Finset.mem_univ (Fin.last m))

/-- Pads circuit `C` to exact gate size `s ≥ C.size` by appending dummy zero-addition gates,
preserving evaluation and combinational depth. -/
def padToSize [Zero K] (C : ArithmeticCircuit K α β) {s : ℕ} (hs : C.size ≤ s) :
    ArithmeticCircuit K α β where
  size := s
  gates k :=
    if hk : k.val < C.size then C.gates ⟨k.val, hk⟩ else ⟨.add, .const 0, .const 0⟩
  outputs b := (C.outputs b).castLE hs

/-- Unfolding equation for `ArithmeticCircuit.padToSize`. -/
theorem padToSize_def [Zero K] (C : ArithmeticCircuit K α β) {s : ℕ} (hs : C.size ≤ s) :
    C.padToSize hs =
      { size := s
        gates := fun k ↦
          if hk : k.val < C.size then C.gates ⟨k.val, hk⟩ else ⟨.add, .const 0, .const 0⟩
        outputs := fun b ↦ (C.outputs b).castLE hs } := by rfl

/-- `C.padToSize hs` has exact gate size `s`. -/
@[simp, grind =]
theorem size_padToSize [Zero K] (C : ArithmeticCircuit K α β) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).size = s := by rfl

private lemma gates_padToSize_lt [Zero K] (C : ArithmeticCircuit K α β) {s : ℕ} (hs : C.size ≤ s)
    (k : Fin (C.padToSize hs).size) (hk : k.val < C.size) :
    (C.padToSize hs).gates k = C.gates ⟨k.val, hk⟩ := by
  dsimp only [padToSize]
  rw [dite_eq_left hk]

/-- Padding a circuit to a larger size preserves evaluation identically. -/
@[simp, grind =]
theorem eval_padToSize [Field K] (C : ArithmeticCircuit K α β) {s : ℕ} (hs : C.size ≤ s)
    (env : α → K) : (C.padToSize hs).eval env = C.eval env := by
  ext b
  have hg : ∀ k : Fin C.size,
      C.gates k = (C.padToSize hs).gates ⟨k.val, lt_of_lt_of_le k.isLt hs⟩ := fun k ↦
    (gates_padToSize_lt C hs
      ⟨k.val, by rw [size_padToSize]; exact lt_of_lt_of_le k.isLt hs⟩ k.isLt).symm
  rw [eval_def, eval_def]
  cases h : C.outputs b with
  | const c =>
    have ho : (C.padToSize hs).outputs b = .const c := by
      dsimp only [padToSize]
      rw [h]
      rfl
    rw [ho, wireVal_const, wireVal_const]
  | input a =>
    have ho : (C.padToSize hs).outputs b = .input a := by
      dsimp only [padToSize]
      rw [h]
      rfl
    rw [ho, wireVal_input, wireVal_input]
  | gate j =>
    have ho : (C.padToSize hs).outputs b =
        .gate ⟨j.val, lt_of_lt_of_le j.isLt (by rw [size_padToSize]; exact hs)⟩ := by
      dsimp only [padToSize]
      rw [h]
      rfl
    rw [ho, wireVal_gate, wireVal_gate]
    exact (gateVal_congr_prefix (C₁ := C) (C₂ := C.padToSize hs)
      (by rw [size_padToSize]; exact hs) hg (fun _ ↦ rfl) j).symm

/-- Padding a circuit to a larger size preserves combinational depth identically. -/
@[simp, grind =]
theorem depth_padToSize [Zero K] (C : ArithmeticCircuit K α β) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).depth = C.depth := by
  have hw : ∀ b, (C.padToSize hs).wireDepth le_rfl ((C.padToSize hs).outputs b) =
      C.wireDepth le_rfl (C.outputs b) := fun b ↦ by
    have hg : ∀ (i : ℕ) (hi : i < C.size),
        (C.padToSize hs).gates ⟨i, lt_of_lt_of_le hi (by rw [size_padToSize]; exact hs)⟩ =
          C.gates ⟨i, hi⟩ := fun i hi ↦
      gates_padToSize_lt C hs ⟨i, by rw [size_padToSize]; omega⟩ hi
    cases h : C.outputs b with
    | const c =>
      have ho : (C.padToSize hs).outputs b = .const c := by
        dsimp only [padToSize]
        rw [h]
        rfl
      rw [ho, wireDepth_const, wireDepth_const]
    | input a =>
      have ho : (C.padToSize hs).outputs b = .input a := by
        dsimp only [padToSize]
        rw [h]
        rfl
      rw [ho, wireDepth_input, wireDepth_input]
    | gate j =>
      have ho : (C.padToSize hs).outputs b =
          .gate ⟨j.val, lt_of_lt_of_le j.isLt (by rw [size_padToSize]; exact hs)⟩ := by
        dsimp only [padToSize]
        rw [h]
        rfl
      rw [ho, wireDepth_gate, wireDepth_gate]
      exact gateDepth_congr_prefix (C₁ := C.padToSize hs) (C₂ := C)
        (by rw [size_padToSize]; exact hs) le_rfl hg j.val j.isLt
  simp only [depth_def, hw]

end Combinators

/-! ### Circuit Computability -/

section Computability

variable {K α β : Type*}

/-- A circuit `C` computes `f : (α → K) → β → K` if `C.eval env = f env` for every
assignment `env : α → K`. -/
def Computes [Field K] (C : ArithmeticCircuit K α β) (f : (α → K) → β → K) : Prop :=
  ∀ env, C.eval env = f env

/-- Unfolding equation for `ArithmeticCircuit.Computes`. -/
theorem computes_def [Field K] (C : ArithmeticCircuit K α β) (f : (α → K) → β → K) :
    C.Computes f = (∀ env, C.eval env = f env) := by rfl

/-- Characterization of `ArithmeticCircuit.Computes`. -/
@[simp, grind =]
theorem computes_iff [Field K] {C : ArithmeticCircuit K α β} {f : (α → K) → β → K} :
    C.Computes f ↔ ∀ env, C.eval env = f env := Iff.rfl

/-- Positive and negative non-vacuity witness for `ArithmeticCircuit.Computes` over any field
and nonempty output type. -/
theorem exists_computes_and_not_computes [Field K] [Nonempty β] :
    ∃ C₁ C₂ : ArithmeticCircuit K α β,
      C₁.Computes (fun _ _ ↦ (0 : K)) ∧ ¬ C₂.Computes (fun _ _ ↦ (0 : K)) :=
  ⟨const (fun _ ↦ 0), const (fun _ ↦ 1), fun _ ↦ by rfl,
    fun h ↦ one_ne_zero (congrFun (h fun _ ↦ 0) (Classical.arbitrary β))⟩

end Computability

end ArithmeticCircuit

/-! ### Circuit Size Complexity and Separation Witness -/

/-- A function `f : (α → K) → β → K` over a field `K` has arithmetic circuit size at most
`s : ℕ` if some circuit `C` with `C.size ≤ s` computes `f`. -/
def HasCircuitSize {K α β : Type*} [Field K] (f : (α → K) → β → K) (s : ℕ) : Prop :=
  ∃ C : ArithmeticCircuit K α β, C.size ≤ s ∧ C.Computes f

/-- Unfolding equation for `HasCircuitSize`. -/
theorem hasCircuitSize_def {K α β : Type*} [Field K] (f : (α → K) → β → K) (s : ℕ) :
    HasCircuitSize f s = ∃ C : ArithmeticCircuit K α β, C.size ≤ s ∧ C.Computes f := by rfl

/-- Characterization of `HasCircuitSize`. -/
@[simp, grind =]
theorem hasCircuitSize_iff {K α β : Type*} [Field K] {f : (α → K) → β → K} {s : ℕ} :
    HasCircuitSize f s ↔ ∃ C : ArithmeticCircuit K α β, C.size ≤ s ∧ C.Computes f := Iff.rfl

/-- Upward monotonicity of `HasCircuitSize` in the gate bound `s ≤ t`. -/
theorem HasCircuitSize.mono {K α β : Type*} [Field K] {f : (α → K) → β → K} {s t : ℕ}
    (h : HasCircuitSize f s) (hst : s ≤ t) : HasCircuitSize f t := by
  rcases h with ⟨C, hsize, hcomp⟩
  exact ⟨C, le_trans hsize hst, hcomp⟩

/-- A function `f` has circuit size at most `s` if and only if it is computed by a circuit of
exact gate size `s`. -/
theorem hasCircuitSize_iff_exists_size_eq {K α β : Type*} [Field K]
    {f : (α → K) → β → K} {s : ℕ} :
    HasCircuitSize f s ↔ ∃ C : ArithmeticCircuit K α β, C.size = s ∧ C.Computes f := by
  constructor
  · rintro ⟨C, hs, hcomp⟩
    exact ⟨C.padToSize hs, C.size_padToSize hs,
      fun env ↦ (C.eval_padToSize hs env).trans (hcomp env)⟩
  · rintro ⟨C, rfl, hcomp⟩
    exact ⟨C, le_rfl, hcomp⟩

/-- Explicit size-`1`, depth-`1` arithmetic circuit computing the two-variable product
`fun x _ ↦ x 0 * x 1` over any field `K`. -/
def mulPairCircuit {K : Type*} : ArithmeticCircuit K (Fin 2) Unit :=
  ArithmeticCircuit.singleGate ⟨.mul, .input 0, .input 1⟩

/-- Unfolding equation for `mulPairCircuit`. -/
theorem mulPairCircuit_def {K : Type*} :
    (mulPairCircuit : ArithmeticCircuit K (Fin 2) Unit) =
      ArithmeticCircuit.singleGate ⟨.mul, .input 0, .input 1⟩ := by rfl

/-- `mulPairCircuit` has gate size `1`. -/
@[simp, grind =]
theorem size_mulPairCircuit {K : Type*} :
    (mulPairCircuit : ArithmeticCircuit K (Fin 2) Unit).size = 1 := by rfl

/-- `mulPairCircuit` has combinational depth `1`. -/
@[simp, grind =]
theorem depth_mulPairCircuit {K : Type*} :
    (mulPairCircuit : ArithmeticCircuit K (Fin 2) Unit).depth = 1 :=
  ArithmeticCircuit.depth_singleGate _

/-- `mulPairCircuit` computes two-variable multiplication `fun x _ ↦ x 0 * x 1`. -/
theorem computes_mulPairCircuit {K : Type*} [Field K] :
    (mulPairCircuit : ArithmeticCircuit K (Fin 2) Unit).Computes (fun x _ ↦ x 0 * x 1) := by
  intro x
  simp [mulPairCircuit_def]

/-- Over any field `K`, two-variable multiplication `fun x _ ↦ x 0 * x 1` cannot be computed by
any arithmetic circuit of size `0`. -/
theorem not_hasCircuitSize_mul_zero {K : Type*} [Field K] :
    ¬ HasCircuitSize (fun (x : Fin 2 → K) (_ : Unit) ↦ x 0 * x 1) 0 := by
  rintro ⟨C, hs, hcomp⟩
  have hsize : C.size = 0 := Nat.eq_zero_of_le_zero hs
  obtain ⟨s, g, out⟩ := C
  dsimp only at hsize
  subst hsize
  cases h : out () with
  | const c =>
    have h00 := congrFun (hcomp fun _ ↦ 0) ()
    have h11 := congrFun (hcomp fun _ ↦ 1) ()
    simp only [ArithmeticCircuit.eval_def, ArithmeticCircuit.wireVal_def, h,
      ArithmeticWire.evalVal_const, mul_zero, mul_one] at h00 h11
    exact zero_ne_one (h00.symm.trans h11)
  | input i =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have h10 := congrFun (hcomp fun j ↦ if j.val = 0 then 1 else 0) ()
      simp only [ArithmeticCircuit.eval_def, ArithmeticCircuit.wireVal_def, h,
        ArithmeticWire.evalVal_input, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
        mul_zero] at h10
      exact one_ne_zero h10
    · have h01 := congrFun (hcomp fun j ↦ if j.val = 1 then 1 else 0) ()
      simp only [ArithmeticCircuit.eval_def, ArithmeticCircuit.wireVal_def, h,
        ArithmeticWire.evalVal_input, Fin.val_zero, Nat.zero_ne_one, ↓reduceIte, Fin.val_one,
        zero_mul] at h01
      exact one_ne_zero h01
  | gate j => exact Fin.elim0 j

/-- Positive and negative circuit-size separation witness over any field `K`: two-variable
multiplication has arithmetic circuit size at most `1` and does not have circuit size `0`. -/
theorem exists_hasCircuitSize_and_not_hasCircuitSize {K : Type*} [Field K] :
    ∃ f : (Fin 2 → K) → Unit → K, HasCircuitSize f 1 ∧ ¬ HasCircuitSize f 0 :=
  ⟨fun x _ ↦ x 0 * x 1, ⟨mulPairCircuit, size_mulPairCircuit.le, computes_mulPairCircuit⟩,
    not_hasCircuitSize_mul_zero⟩

end NumericalAnalysis
