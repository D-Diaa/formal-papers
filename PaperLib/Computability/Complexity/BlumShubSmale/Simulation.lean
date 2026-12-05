module

public import PaperLib.Computability.Complexity.BlumShubSmale.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blum–Shub–Smale Machines: Simulation, Graph Compilation, Reindexing, and Straight-Line Programs

This module develops graph-based machine construction, lockstep simulation infrastructure,
straight-line operation lists, coordinate reindexing invariance, and straight-line compilation for
Blum–Shub–Smale (BSS) machines built on `PaperLib.Computability.Complexity.BlumShubSmale.Basic`:

- **Reachability and simulation**: multi-step non-halting execution `BSSReachesIn` with
  transitivity, addition/truncation laws for `runFrom`, and the bisimulation lifting theorem
  `simulation_runFrom`.
- **Finite-state graph machines**: typed control-graph nodes `GraphNode`, embeddings
  `GraphNode.toBSSNode`, `liftNode`, `mkGraphConfig`, `mkGraphMachine`, and single-step lemmas.
- **Prefix compilation and register passes**: sequential operation folding `foldOps`, prefix-body
  state machines `PrefixState`/`prefixNode` with `prefix_run_reaches`, linear head-walking
  lemma `walk_steps_reaches`, and indexed register passes `natPass`, `saveNegPass`, and
  `zeroRangePass`.
- **Reindexing invariance and straight-line machines**: `isBSSDecidableOn_iff_equiv`,
  `isBSSSemidecidableOn_iff_equiv`, straight-line compilation `BSSMachine.ofOps`, exact step
  evaluation `BSSMachine.runSteps_ofOps`, `BSSMachine.eval_ofOps`, and `IsBSSComputable.ofOps`.

## Main definitions

- `PaperLib.Computability.BSSReachesIn`, `PaperLib.Computability.GraphNode`,
  `PaperLib.Computability.mkGraphConfig`, `PaperLib.Computability.mkGraphMachine`,
  `PaperLib.Computability.liftNode`, `PaperLib.Computability.foldOps`,
  `PaperLib.Computability.PrefixState`, `PaperLib.Computability.prefixNode`,
  `PaperLib.Computability.natPass`, `PaperLib.Computability.saveNegPass`,
  `PaperLib.Computability.zeroRangePass`, `PaperLib.Computability.BSSMachine.ofOps`:
  reachability, graph-machine constructors, prefix passes, and straight-line compilation.

## Main results

- `PaperLib.Computability.simulation_runFrom`: multi-step bisimulation lifting.
- `PaperLib.Computability.isBSSDecidableOn_iff_equiv`,
  `PaperLib.Computability.isBSSSemidecidableOn_iff_equiv`: coordinate-reindexing invariance for
  decidability and semidecidability.
- `PaperLib.Computability.BSSMachine.runSteps_ofOps`,
  `PaperLib.Computability.BSSMachine.eval_ofOps`, `PaperLib.Computability.IsBSSComputable.ofOps`:
  straight-line BSS compilation correctness.

## References

- L. Blum, M. Shub, and S. Smale, *On a theory of computation and complexity over the real
  numbers: NP-completeness, recursive functions and universal machines*, Bulletin of the American
  Mathematical Society 21 (1989), no. 1, 1–46, doi:10.1090/s0273-0979-1989-15750-9.
- L. Blum, F. Cucker, M. Shub, and S. Smale, *Complexity and Real Computation*, Springer-Verlag,
  1998, ISBN 978-0-387-98281-6, doi:10.1007/978-1-4612-0701-6.
-/

public section

namespace PaperLib.Computability

section ReachabilityAndSimulation

/-- Multi-step non-halting reachability for `M`: `BSSReachesIn M k cfg cfg'` holds when `M`
transitions in `k` non-output steps from configuration `cfg` to `cfg'`. -/
@[expose] def BSSReachesIn {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) :
    ℕ → BSSConfig R M.numNodes → BSSConfig R M.numNodes → Prop
  | 0, cfg, cfg' => cfg' = cfg
  | k + 1, cfg, cfg' => ∃ cfg₁, M.step cfg = .inr cfg₁ ∧ BSSReachesIn M k cfg₁ cfg'

/-- Definitional base case (`0` steps) for `BSSReachesIn`. -/
@[simp, grind =] lemma bssReachesIn_zero {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (cfg cfg' : BSSConfig R M.numNodes) :
    BSSReachesIn M 0 cfg cfg' ↔ cfg' = cfg := Iff.rfl

/-- Definitional successor case (`k + 1` steps) for `BSSReachesIn`. -/
lemma bssReachesIn_succ {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ} (M : BSSMachine R N K)
    (k : ℕ) (cfg cfg' : BSSConfig R M.numNodes) :
    BSSReachesIn M (k + 1) cfg cfg' ↔
      ∃ cfg₁, M.step cfg = .inr cfg₁ ∧ BSSReachesIn M k cfg₁ cfg' := Iff.rfl

/-- A single non-halting step `M.step cfg = .inr cfg'` witnesses `BSSReachesIn M 1 cfg cfg'`. -/
lemma reachesIn_one {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {cfg cfg' : BSSConfig R M.numNodes} (h : M.step cfg = .inr cfg') :
    BSSReachesIn M 1 cfg cfg' := ⟨cfg', h, rfl⟩

/-- Transitivity of `BSSReachesIn`: combining `k₁` steps and `k₂` steps yields `k₁ + k₂` steps. -/
lemma reachesIn_trans {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {k₁ k₂ : ℕ} {cfg₀ cfg₁ cfg₂ : BSSConfig R M.numNodes}
    (h₁ : BSSReachesIn M k₁ cfg₀ cfg₁) (h₂ : BSSReachesIn M k₂ cfg₁ cfg₂) :
    BSSReachesIn M (k₁ + k₂) cfg₀ cfg₂ := by
  induction k₁ generalizing cfg₀ with
  | zero => rw [bssReachesIn_zero] at h₁; subst h₁; simpa using h₂
  | succ k₁ ih =>
    obtain ⟨cfg_mid, hstep, hrest⟩ := h₁
    rw [show k₁ + 1 + k₂ = k₁ + k₂ + 1 by omega]
    exact ⟨cfg_mid, hstep, ih hrest⟩

/-- Executing `M` for `k + m` steps from `cfg₀` after reaching `cfg₁` in `k` steps agrees with
executing `M` for `m` steps from `cfg₁`. -/
lemma reachesIn_runFrom_add {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {k : ℕ} {cfg₀ cfg₁ : BSSConfig R M.numNodes}
    (h : BSSReachesIn M k cfg₀ cfg₁) (m : ℕ) : M.runFrom (k + m) cfg₀ = M.runFrom m cfg₁ := by
  induction k generalizing cfg₀ with
  | zero => rw [bssReachesIn_zero] at h; subst h; simp
  | succ k ih =>
    obtain ⟨cfg_mid, hstep, hrest⟩ := h
    rw [show k + 1 + m = k + m + 1 by omega, M.runFrom_succ_of_step_inr (k + m) hstep]
    exact ih hrest

/-- If `M` takes at least `k` non-halting steps from `cfg₀`, then `runFrom m cfg₀ = none` for
every `m ≤ k`. -/
lemma reachesIn_runFrom_none_of_le {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {k m : ℕ} {cfg₀ cfg₁ : BSSConfig R M.numNodes}
    (h : BSSReachesIn M k cfg₀ cfg₁) (hm : m ≤ k) : M.runFrom m cfg₀ = none := by
  induction k generalizing m cfg₀ with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact M.runFrom_zero cfg₀
  | succ k ih =>
    cases m with
    | zero => exact M.runFrom_zero cfg₀
    | succ m =>
      obtain ⟨cfg_mid, hstep, hrest⟩ := h
      rw [M.runFrom_succ_of_step_inr m hstep]
      exact ih hrest (Nat.le_of_succ_le_succ hm)

/-- Characterization of `M.runFrom m cfg₀ = some out` after reaching `cfg₁` in `k` non-halting
steps. -/
lemma reachesIn_runFrom_some_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {k : ℕ} {cfg₀ cfg₁ : BSSConfig R M.numNodes}
    (h : BSSReachesIn M k cfg₀ cfg₁) (m : ℕ) (out : Fin K → R) :
    M.runFrom m cfg₀ = some out ↔ k < m ∧ M.runFrom (m - k) cfg₁ = some out := by
  constructor
  · intro hm
    by_cases hle : m ≤ k
    · rw [reachesIn_runFrom_none_of_le M h hle] at hm; simp at hm
    · have hlt : k < m := Nat.lt_of_not_le hle
      exact ⟨hlt, by
        rwa [← Nat.add_sub_of_le (Nat.le_of_lt hlt), reachesIn_runFrom_add M h] at hm⟩
  · rintro ⟨hlt, hm⟩
    rwa [← Nat.add_sub_of_le (Nat.le_of_lt hlt), reachesIn_runFrom_add M h]

/-- Bisimulation lifting theorem: a single-step simulation from `M` into multi-step (`≥ 1`)
executions of `M'` yields bidirectional preservation of halting runs and output relations. -/
theorem simulation_runFrom {R : Type*} [Ring R] [LinearOrder R] {N K N' K' : ℕ}
    (M : BSSMachine R N K) (M' : BSSMachine R N' K')
    (Rel : BSSConfig R M.numNodes → BSSConfig R M'.numNodes → Prop)
    (OutRel : (Fin K → R) → (Fin K' → R) → Prop)
    (hstep : ∀ cfg cfg', Rel cfg cfg' →
      (∀ out, M.step cfg = .inl out →
        ∃ k out', M'.runFrom k cfg' = some out' ∧ OutRel out out') ∧
      (∀ cfg₁, M.step cfg = .inr cfg₁ →
        ∃ k cfg₁', 1 ≤ k ∧ BSSReachesIn M' k cfg' cfg₁' ∧ Rel cfg₁ cfg₁')) :
    ∀ cfg cfg', Rel cfg cfg' →
      (∀ n out, M.runFrom n cfg = some out →
        ∃ m out', M'.runFrom m cfg' = some out' ∧ OutRel out out') ∧
      (∀ m out', M'.runFrom m cfg' = some out' →
        ∃ n out, M.runFrom n cfg = some out ∧ OutRel out out') := by
  intro cfg cfg' hrel
  refine ⟨fun n out hn ↦ ?_, fun m out' hm ↦ ?_⟩
  · induction n generalizing cfg cfg' with
    | zero => simp at hn
    | succ n ih =>
      rw [M.runFrom_succ] at hn
      cases hs : M.step cfg with
      | inl out₀ =>
        rw [hs] at hn; cases Option.some.inj hn; exact (hstep cfg cfg' hrel).1 out hs
      | inr cfg₁ =>
        rw [hs] at hn
        obtain ⟨k, cfg₁', _, hreach, hrel₁⟩ := (hstep cfg cfg' hrel).2 cfg₁ hs
        obtain ⟨m, out', hm, hout⟩ := ih cfg₁ cfg₁' hrel₁ hn
        exact ⟨k + m, out', by rw [reachesIn_runFrom_add M' hreach m]; exact hm, hout⟩
  · induction m using Nat.strong_induction_on generalizing cfg cfg' with
    | ind m ih =>
      cases hs : M.step cfg with
      | inl out₀ =>
        obtain ⟨k, out'', hk, hout⟩ := (hstep cfg cfg' hrel).1 out₀ hs
        cases M'.runFrom_unique hk hm
        exact ⟨1, out₀, M.runFrom_succ_of_step_inl 0 hs, hout⟩
      | inr cfg₁ =>
        obtain ⟨k, cfg₁', hk1, hreach, hrel₁⟩ := (hstep cfg cfg' hrel).2 cfg₁ hs
        obtain ⟨hlt, hm'⟩ := (reachesIn_runFrom_some_iff M' hreach m out').mp hm
        obtain ⟨n, out, hn, hout⟩ := ih (m - k) (by omega) cfg₁ cfg₁' hrel₁ hm'
        exact ⟨n + 1, out, by rw [M.runFrom_succ_of_step_inr n hs, hn], hout⟩

end ReachabilityAndSimulation

section GraphMachines

/-- Typed BSS control-graph node indexed by an arbitrary finite state type `σ`. -/
inductive GraphNode (R : Type*) (σ : Type*) : Type _
  /-- Input node advancing control to state `next : σ`. -/
  | input (next : σ) : GraphNode R σ
  /-- Computation node applying `op` relative to the head and advancing to `next : σ`. -/
  | compute (op : BSSOp R) (next : σ) : GraphNode R σ
  /-- Three-way sign branch testing whether cell `head + src` is `< 0`, `= 0`, or `> 0`. -/
  | branch (src : ℤ) (ltNext eqNext gtNext : σ) : GraphNode R σ
  /-- Shift node moving the tape head by `dir.delta` and advancing to `next : σ`. -/
  | shift (dir : BSSShiftDir) (next : σ) : GraphNode R σ
  /-- Halting output node. -/
  | output : GraphNode R σ

/-- Translate a typed `GraphNode R σ` into a concrete `BSSNode R n` along `e : σ ≃ Fin n`. -/
@[expose] def GraphNode.toBSSNode {R σ : Type*} {n : ℕ} (e : σ ≃ Fin n) :
    GraphNode R σ → BSSNode R n
  | .input next => .input (e next)
  | .compute op next => .compute op (e next)
  | .branch src l e' g => .branch src (e l) (e e') (e g)
  | .shift dir next => .shift dir (e next)
  | .output => .output

/-- Definitional equation for `GraphNode.toBSSNode` on `.input`. -/
@[simp, grind =] lemma GraphNode.toBSSNode_input {R σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (next : σ) : (GraphNode.input (R := R) next).toBSSNode e = .input (e next) := rfl

/-- Definitional equation for `GraphNode.toBSSNode` on `.compute`. -/
@[simp, grind =] lemma GraphNode.toBSSNode_compute {R σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (op : BSSOp R) (next : σ) :
    (GraphNode.compute op next).toBSSNode e = .compute op (e next) := rfl

/-- Definitional equation for `GraphNode.toBSSNode` on `.branch`. -/
@[simp, grind =] lemma GraphNode.toBSSNode_branch {R σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (src : ℤ) (l e' g : σ) :
    (GraphNode.branch (R := R) src l e' g).toBSSNode e = .branch src (e l) (e e') (e g) := rfl

/-- Definitional equation for `GraphNode.toBSSNode` on `.shift`. -/
@[simp, grind =] lemma GraphNode.toBSSNode_shift {R σ : Type*} {n : ℕ} (e : σ ≃ Fin n)
    (dir : BSSShiftDir) (next : σ) :
    (GraphNode.shift (R := R) dir next).toBSSNode e = .shift dir (e next) := rfl

/-- Definitional equation for `GraphNode.toBSSNode` on `.output`. -/
@[simp, grind =] lemma GraphNode.toBSSNode_output {R σ : Type*} {n : ℕ} (e : σ ≃ Fin n) :
    (GraphNode.output : GraphNode R σ).toBSSNode e = .output := rfl

/-- Construct a `BSSConfig R (Fintype.card σ)` from a typed state `s : σ`, head `h`,
and tape `t`. -/
@[expose] noncomputable def mkGraphConfig {R σ : Type*} [Fintype σ] (s : σ) (h : ℤ) (t : ℤ → R) :
    BSSConfig R (Fintype.card σ) := ⟨Fintype.equivFin σ s, h, t⟩

/-- Active control-node index of `mkGraphConfig s h t`. -/
@[simp, grind =] lemma mkGraphConfig_node {R σ : Type*} [Fintype σ] (s : σ) (h : ℤ)
    (t : ℤ → R) : (mkGraphConfig s h t).node = Fintype.equivFin σ s := rfl

/-- Tape-head position of `mkGraphConfig s h t`. -/
@[simp, grind =] lemma mkGraphConfig_head {R σ : Type*} [Fintype σ] (s : σ) (h : ℤ)
    (t : ℤ → R) : (mkGraphConfig s h t).head = h := rfl

/-- Tape function of `mkGraphConfig s h t`. -/
@[simp, grind =] lemma mkGraphConfig_tape {R σ : Type*} [Fintype σ] (s : σ) (h : ℤ)
    (t : ℤ → R) : (mkGraphConfig s h t).tape = t := rfl

/-- Compile a finite typed transition table `nodes : σ → GraphNode R σ` with start state `start`
into a `BSSMachine R N K`. -/
@[expose] noncomputable def mkGraphMachine {R σ : Type*} [Fintype σ] {N K : ℕ}
    (start : σ) (nodes : σ → GraphNode R σ) : BSSMachine R N K :=
  let e := Fintype.equivFin σ
  { numNodes := Fintype.card σ, start := e start,
    nodes := fun q ↦ (nodes (e.symm q)).toBSSNode e }

/-- Start node of `mkGraphMachine start nodes` is `Fintype.equivFin σ start`. -/
@[simp, grind =] lemma mkGraphMachine_start {R σ : Type*} [Fintype σ] {N K : ℕ}
    (start : σ) (nodes : σ → GraphNode R σ) :
    (mkGraphMachine (N := N) (K := K) start nodes).start = Fintype.equivFin σ start := rfl

/-- Initial configuration of `mkGraphMachine start nodes` on `x` equals
`mkGraphConfig start 0 (initTape x)`. -/
@[simp, grind =] lemma mkGraphMachine_initConfig {R σ : Type*} [Zero R] [Fintype σ] {N K : ℕ}
    (start : σ) (nodes : σ → GraphNode R σ) (x : Fin N → R) :
    (mkGraphMachine (N := N) (K := K) start nodes).initConfig x =
      mkGraphConfig start 0 (initTape x) := rfl

/-- Transition table lookup in `mkGraphMachine` at an arbitrary node index `q`. -/
@[simp, grind =] lemma mkGraphMachine_nodes {R σ : Type*} [Fintype σ] {N K : ℕ}
    (start : σ) (nodes : σ → GraphNode R σ) (q : Fin (Fintype.card σ)) :
    (mkGraphMachine (N := N) (K := K) start nodes).nodes q =
      (nodes ((Fintype.equivFin σ).symm q)).toBSSNode (Fintype.equivFin σ) := rfl

/-- Transition table lookup in `mkGraphMachine` at `Fintype.equivFin σ s`. -/
lemma mkGraphMachine_nodes_equivFin {R σ : Type*} [Fintype σ] {N K : ℕ}
    (start : σ) (nodes : σ → GraphNode R σ) (s : σ) :
    (mkGraphMachine (N := N) (K := K) start nodes).nodes (Fintype.equivFin σ s) =
      (nodes s).toBSSNode (Fintype.equivFin σ) := by
  simp [mkGraphMachine]

/-- Single-step transition of `mkGraphMachine` at an `.input` node. -/
lemma step_mkGraphMachine_of_input {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start next : σ} {nodes : σ → GraphNode R σ} {s : σ} {h : ℤ} {t : ℤ → R}
    (hs : nodes s = .input next) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inr (mkGraphConfig next h t) :=
  BSSMachine.step_of_input _ _ (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode])

/-- Single-step transition of `mkGraphMachine` at a `.compute` node. -/
lemma step_mkGraphMachine_of_compute {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start next : σ} {nodes : σ → GraphNode R σ} {s : σ} {op : BSSOp R}
    {h : ℤ} {t : ℤ → R} (hs : nodes s = .compute op next) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inr (mkGraphConfig next h (op.apply h t)) :=
  BSSMachine.step_of_compute _ _ (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode])

/-- Single-step transition of `mkGraphMachine` along the `< 0` branch. -/
lemma step_mkGraphMachine_of_branch_lt {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start l e g : σ} {nodes : σ → GraphNode R σ} {s : σ} {src h : ℤ} {t : ℤ → R}
    (hs : nodes s = .branch src l e g) (hv : t (h + src) < 0) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inr (mkGraphConfig l h t) :=
  BSSMachine.step_of_branch_lt (mkGraphMachine start nodes) (mkGraphConfig s h t)
    (e := Fintype.equivFin σ e) (g := Fintype.equivFin σ g)
    (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode]) hv

/-- Single-step transition of `mkGraphMachine` along the `= 0` branch. -/
lemma step_mkGraphMachine_of_branch_eq {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start l e g : σ} {nodes : σ → GraphNode R σ} {s : σ} {src h : ℤ} {t : ℤ → R}
    (hs : nodes s = .branch src l e g) (hv : t (h + src) = 0) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inr (mkGraphConfig e h t) :=
  BSSMachine.step_of_branch_eq (mkGraphMachine start nodes) (mkGraphConfig s h t)
    (l := Fintype.equivFin σ l) (g := Fintype.equivFin σ g)
    (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode]) hv

/-- Single-step transition of `mkGraphMachine` along the `> 0` branch. -/
lemma step_mkGraphMachine_of_branch_gt {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start l e g : σ} {nodes : σ → GraphNode R σ} {s : σ} {src h : ℤ} {t : ℤ → R}
    (hs : nodes s = .branch src l e g) (hv : 0 < t (h + src)) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inr (mkGraphConfig g h t) :=
  BSSMachine.step_of_branch_gt (mkGraphMachine start nodes) (mkGraphConfig s h t)
    (l := Fintype.equivFin σ l) (e := Fintype.equivFin σ e)
    (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode]) hv

/-- Single-step transition of `mkGraphMachine` at a `.shift` node. -/
lemma step_mkGraphMachine_of_shift {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start next : σ} {nodes : σ → GraphNode R σ} {s : σ} {dir : BSSShiftDir}
    {h : ℤ} {t : ℤ → R} (hs : nodes s = .shift dir next) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inr (mkGraphConfig next (h + dir.delta) t) :=
  BSSMachine.step_of_shift _ _ (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode])

/-- Single-step transition of `mkGraphMachine` at an `.output` node. -/
lemma step_mkGraphMachine_of_output {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N K : ℕ} {start : σ} {nodes : σ → GraphNode R σ} {s : σ} {h : ℤ} {t : ℤ → R}
    (hs : nodes s = .output) :
    (mkGraphMachine (N := N) (K := K) start nodes).step (mkGraphConfig s h t) =
      Sum.inl (fun j : Fin K ↦ t (h + (j.1 : ℤ))) :=
  BSSMachine.step_of_output _ _ (by simp [mkGraphMachine, mkGraphConfig, hs, GraphNode.toBSSNode])

/-- Characterization of halting output steps `M.step cfg = .inl out`. -/
lemma step_eq_inl_iff {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (cfg : BSSConfig R M.numNodes) (out : Fin K → R) :
    M.step cfg = .inl out ↔
      M.nodes cfg.node = .output ∧ out = (fun j : Fin K ↦ cfg.tape (cfg.head + (j.1 : ℤ))) := by
  constructor
  · intro hs
    have hnode : M.nodes cfg.node = .output := by
      cases hnd : M.nodes cfg.node with
      | input nxt => rw [M.step_of_input cfg hnd] at hs; simp at hs
      | compute op nxt => rw [M.step_of_compute cfg hnd] at hs; simp at hs
      | branch src l e g =>
        rcases lt_trichotomy (cfg.tape (cfg.head + src)) 0 with hv | hv | hv
        · rw [M.step_of_branch_lt cfg hnd hv] at hs; simp at hs
        · rw [M.step_of_branch_eq cfg hnd hv] at hs; simp at hs
        · rw [M.step_of_branch_gt cfg hnd hv] at hs; simp at hs
      | shift dir nxt => rw [M.step_of_shift cfg hnd] at hs; simp at hs
      | output => rfl
    rw [M.step_of_output cfg hnode] at hs; exact ⟨hnode, (Sum.inl.inj hs).symm⟩
  · rintro ⟨hnode, rfl⟩; exact M.step_of_output cfg hnode

/-- Embed a node `q : Fin M.numNodes` of `M` into `GraphNode R σ` along `embed`, redirecting
`.output` nodes via `onOutput`. -/
@[expose] def liftNode {R σ : Type*} {N K : ℕ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    (q : Fin M.numNodes) : GraphNode R σ :=
  match M.nodes q with
  | .input nxt => .input (embed nxt)
  | .compute op nxt => .compute op (embed nxt)
  | .branch src l e g => .branch src (embed l) (embed e) (embed g)
  | .shift dir nxt => .shift dir (embed nxt)
  | .output => onOutput q

lemma liftNode_of_input {R σ : Type*} {N K : ℕ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    {q nxt : Fin M.numNodes} (h : M.nodes q = .input nxt) :
    liftNode M embed onOutput q = .input (embed nxt) := by simp [liftNode, h]

lemma liftNode_of_compute {R σ : Type*} {N K : ℕ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    {q : Fin M.numNodes} {op : BSSOp R} {nxt : Fin M.numNodes}
    (h : M.nodes q = .compute op nxt) :
    liftNode M embed onOutput q = .compute op (embed nxt) := by simp [liftNode, h]

lemma liftNode_of_branch {R σ : Type*} {N K : ℕ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    {q : Fin M.numNodes} {src : ℤ} {l e g : Fin M.numNodes}
    (h : M.nodes q = .branch src l e g) :
    liftNode M embed onOutput q = .branch src (embed l) (embed e) (embed g) := by
  simp [liftNode, h]

lemma liftNode_of_shift {R σ : Type*} {N K : ℕ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    {q : Fin M.numNodes} {dir : BSSShiftDir} {nxt : Fin M.numNodes}
    (h : M.nodes q = .shift dir nxt) :
    liftNode M embed onOutput q = .shift dir (embed nxt) := by simp [liftNode, h]

@[simp] lemma liftNode_of_output {R σ : Type*} {N K : ℕ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    {q : Fin M.numNodes} (h : M.nodes q = .output) :
    liftNode M embed onOutput q = onOutput q := by simp [liftNode, h]

/-- Any non-halting step `M.step cfg = .inr cfg₁` lifts along `liftNode` to a single step of
`mkGraphMachine`. -/
lemma step_mkGraphMachine_liftNode {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ]
    {N N' K K' : ℕ} {start : σ} {nodes : σ → GraphNode R σ} (M : BSSMachine R N K)
    (embed : Fin M.numNodes → σ) (onOutput : Fin M.numNodes → GraphNode R σ)
    (hnodes : ∀ q, nodes (embed q) = liftNode M embed onOutput q)
    {cfg cfg₁ : BSSConfig R M.numNodes} (hs : M.step cfg = .inr cfg₁) :
    (mkGraphMachine (N := N') (K := K') start nodes).step
      (mkGraphConfig (embed cfg.node) cfg.head cfg.tape) =
      Sum.inr (mkGraphConfig (embed cfg₁.node) cfg₁.head cfg₁.tape) := by
  classical
  cases hnd : M.nodes cfg.node with
  | input nxt =>
    rw [M.step_of_input cfg hnd] at hs; cases Sum.inr.inj hs
    exact step_mkGraphMachine_of_input (by simp [hnodes, liftNode, hnd])
  | compute op nxt =>
    rw [M.step_of_compute cfg hnd] at hs; cases Sum.inr.inj hs
    exact step_mkGraphMachine_of_compute (by simp [hnodes, liftNode, hnd])
  | branch src l e g =>
    rcases lt_trichotomy (cfg.tape (cfg.head + src)) 0 with hv1 | hv2 | hv3
    · rw [M.step_of_branch_lt cfg hnd hv1] at hs; cases Sum.inr.inj hs
      exact step_mkGraphMachine_of_branch_lt (e := embed e) (g := embed g)
        (by simp [hnodes, liftNode, hnd]) hv1
    · rw [M.step_of_branch_eq cfg hnd hv2] at hs; cases Sum.inr.inj hs
      exact step_mkGraphMachine_of_branch_eq (l := embed l) (g := embed g)
        (by simp [hnodes, liftNode, hnd]) hv2
    · rw [M.step_of_branch_gt cfg hnd hv3] at hs; cases Sum.inr.inj hs
      exact step_mkGraphMachine_of_branch_gt (l := embed l) (e := embed e)
        (by simp [hnodes, liftNode, hnd]) hv3
  | shift dir nxt =>
    rw [M.step_of_shift cfg hnd] at hs; cases Sum.inr.inj hs
    exact step_mkGraphMachine_of_shift (by simp [hnodes, liftNode, hnd])
  | output =>
    rw [M.step_of_output cfg hnd] at hs; simp at hs

end GraphMachines

section PrefixAndPasses

/-- Sequential application of a list of elementary operations `ops` relative to head `head`. -/
@[expose] def foldOps {R : Type*} [Ring R] (head : ℤ) (ops : List (BSSOp R))
    (tape : ℤ → R) : ℤ → R :=
  ops.foldl (fun t op ↦ op.apply head t) tape

/-- Definitional unfolding lemma for `foldOps`. -/
lemma foldOps_def {R : Type*} [Ring R] (head : ℤ) (ops : List (BSSOp R)) (tape : ℤ → R) :
    foldOps head ops tape = ops.foldl (fun t op ↦ op.apply head t) tape := rfl

@[simp, grind =] lemma foldOps_nil {R : Type*} [Ring R] (head : ℤ) (tape : ℤ → R) :
    foldOps head [] tape = tape := rfl

@[simp, grind =] lemma foldOps_cons {R : Type*} [Ring R] (head : ℤ) (op : BSSOp R)
    (ops : List (BSSOp R)) (tape : ℤ → R) :
    foldOps head (op :: ops) tape = foldOps head ops (op.apply head tape) := rfl

@[simp, grind =] lemma foldOps_append {R : Type*} [Ring R] (head : ℤ) (ops₁ ops₂ : List (BSSOp R))
    (tape : ℤ → R) :
    foldOps head (ops₁ ++ ops₂) tape = foldOps head ops₂ (foldOps head ops₁ tape) :=
  List.foldl_append

/-- State space obtained by prepending an `L`-step initialization prefix to a graph body `σ`. -/
abbrev PrefixState (L : ℕ) (σ : Type*) : Type _ := Fin (L + 1) ⊕ σ

/-- Control-graph transition table prepending straight-line `ops` before entering `entry` in
`body`. -/
@[expose] def prefixNode {R σ : Type*} (ops : List (BSSOp R)) (entry : σ)
    (body : σ → GraphNode R σ) : PrefixState ops.length σ → GraphNode R (PrefixState ops.length σ)
  | .inl k =>
    if hk : k.1 < ops.length then .compute (ops[k.1]'hk) (.inl ⟨k.1 + 1, Nat.succ_lt_succ hk⟩)
    else .input (.inr entry)
  | .inr s =>
    match body s with
    | .input nxt => .input (.inr nxt)
    | .compute op nxt => .compute op (.inr nxt)
    | .branch src l e g => .branch src (.inr l) (.inr e) (.inr g)
    | .shift dir nxt => .shift dir (.inr nxt)
    | .output => .output

/-- Transition of `prefixNode` on any body state `.inr s`. -/
@[simp, grind =] lemma prefixNode_inr {R σ : Type*} (ops : List (BSSOp R)) (entry : σ)
    (body : σ → GraphNode R σ) (s : σ) :
    prefixNode ops entry body (.inr s) = match body s with
      | .input nxt => .input (.inr nxt)
      | .compute op nxt => .compute op (.inr nxt)
      | .branch src l e g => .branch src (.inr l) (.inr e) (.inr g)
      | .shift dir nxt => .shift dir (.inr nxt)
      | .output => .output := rfl

/-- Executing the `ops` prefix reaches `.inr entry` with head `0` and tape `foldOps 0 ops t`
in `ops.length + 1` steps. -/
lemma prefix_run_reaches {R σ : Type*} [Ring R] [LinearOrder R] [Fintype σ] {N K : ℕ}
    (ops : List (BSSOp R)) (entry : σ) (body : σ → GraphNode R σ) (t : ℤ → R) :
    BSSReachesIn (mkGraphMachine (N := N) (K := K) (.inl ⟨0, Nat.zero_lt_succ _⟩)
        (prefixNode ops entry body)) (ops.length + 1)
      (mkGraphConfig (σ := PrefixState ops.length σ) (.inl ⟨0, Nat.zero_lt_succ _⟩) 0 t)
      (mkGraphConfig (σ := PrefixState ops.length σ) (.inr entry) 0 (foldOps 0 ops t)) := by
  suffices ∀ d k (hdk : d + k = ops.length) (t₀ : ℤ → R),
      BSSReachesIn (mkGraphMachine (N := N) (K := K) (.inl ⟨0, Nat.zero_lt_succ _⟩)
          (prefixNode ops entry body)) (d + 1)
        (mkGraphConfig (σ := PrefixState ops.length σ) (.inl ⟨k, by omega⟩) 0 t₀)
        (mkGraphConfig (σ := PrefixState ops.length σ) (.inr entry) 0
          (foldOps 0 (ops.drop k) t₀)) by
    simpa using this ops.length 0 (by simp) t
  intro d; induction d with
  | zero =>
    intro k hk t₀
    have hk' : k = ops.length := by omega
    subst hk'
    rw [Nat.zero_add, List.drop_length, foldOps_nil]
    exact reachesIn_one _ (step_mkGraphMachine_of_input (by simp [prefixNode]))
  | succ d ih =>
    intro k hdk t₀; have hk : k < ops.length := by omega
    have hnd : prefixNode ops entry body (.inl ⟨k, by omega⟩) =
        .compute (ops[k]'hk) (.inl ⟨k + 1, by omega⟩) := by
      simp [prefixNode, dite_eq_left hk]
    have hstep := step_mkGraphMachine_of_compute (N := N) (K := K)
      (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := prefixNode ops entry body)
      (s := .inl ⟨k, by omega⟩) (h := 0) (t := t₀) hnd
    rw [List.drop_eq_getElem_cons hk, foldOps_cons]; exact ⟨_, hstep, ih (k + 1) (by omega) _⟩

/-- Walk `M` along a line of configurations parameterized by `hc : ℤ` in steps of `stepDelta`
until reaching `target`, then transition to `doneState`. -/
lemma walk_steps_reaches {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (stepCount : ℕ)
    (findState : ℤ → BSSConfig R M.numNodes) (doneState : BSSConfig R M.numNodes)
    (stepDelta target : ℤ)
    (hdone : M.step (findState target) = .inr doneState)
    (hstep : ∀ hc : ℤ, hc ≠ target →
      BSSReachesIn M stepCount (findState hc) (findState (hc + stepDelta))) :
    ∀ (d : ℕ) (hc : ℤ), hc + (d : ℤ) * stepDelta = target →
      ∃ k, 1 ≤ k ∧ BSSReachesIn M k (findState hc) doneState := by
  intro d; induction d with
  | zero =>
    intro hc heq; have hct : hc = target := by simpa using heq
    subst hct; exact ⟨1, le_refl 1, reachesIn_one M hdone⟩
  | succ d ih =>
    intro hc heq; by_cases hct : hc = target
    · subst hct; exact ⟨1, le_refl 1, reachesIn_one M hdone⟩
    · have heq' : hc + stepDelta + (d : ℤ) * stepDelta = target := by
        push_cast at heq; linarith
      obtain ⟨k, hk1, hrest⟩ := ih (hc + stepDelta) heq'
      exact ⟨stepCount + k, by omega, reachesIn_trans M (hstep hc hct) hrest⟩

/-- Read-locality invariant for `BSSOp`: all source cells read by `op` satisfy `P`. -/
@[expose] def BSSOp.ReadsOutside {R : Type*} (P : ℤ → Prop) : BSSOp R → Prop
  | .const _ _ => True
  | .copy _ s => P s
  | .add _ s₁ s₂ => P s₁ ∧ P s₂
  | .sub _ s₁ s₂ => P s₁ ∧ P s₂
  | .mul _ s₁ s₂ => P s₁ ∧ P s₂

/-- Definitional unfolding lemma for `BSSOp.ReadsOutside`. -/
lemma BSSOp.readsOutside_def {R : Type*} (P : ℤ → Prop) (op : BSSOp R) :
    op.ReadsOutside P = match op with
      | .const _ _ => True
      | .copy _ s => P s
      | .add _ s₁ s₂ => P s₁ ∧ P s₂
      | .sub _ s₁ s₂ => P s₁ ∧ P s₂
      | .mul _ s₁ s₂ => P s₁ ∧ P s₂ := rfl

@[simp, grind =] lemma BSSOp.readsOutside_const {R : Type*} (P : ℤ → Prop) (d : ℤ) (c : R) :
    (BSSOp.const d c).ReadsOutside P ↔ True := Iff.rfl

@[simp, grind =] lemma BSSOp.readsOutside_copy {R : Type*} (P : ℤ → Prop) (d s : ℤ) :
    (BSSOp.copy d s : BSSOp R).ReadsOutside P ↔ P s := Iff.rfl

@[simp, grind =] lemma BSSOp.readsOutside_add {R : Type*} (P : ℤ → Prop) (d s₁ s₂ : ℤ) :
    (BSSOp.add d s₁ s₂ : BSSOp R).ReadsOutside P ↔ P s₁ ∧ P s₂ := Iff.rfl

@[simp, grind =] lemma BSSOp.readsOutside_sub {R : Type*} (P : ℤ → Prop) (d s₁ s₂ : ℤ) :
    (BSSOp.sub d s₁ s₂ : BSSOp R).ReadsOutside P ↔ P s₁ ∧ P s₂ := Iff.rfl

@[simp, grind =] lemma BSSOp.readsOutside_mul {R : Type*} (P : ℤ → Prop) (d s₁ s₂ : ℤ) :
    (BSSOp.mul d s₁ s₂ : BSSOp R).ReadsOutside P ↔ P s₁ ∧ P s₂ := Iff.rfl

/-- Values computed at head `0` depend only on cells satisfying `P`. -/
lemma BSSOp.value_congr {R : Type*} [Ring R] {P : ℤ → Prop} {op : BSSOp R}
    (hop : op.ReadsOutside P) {t₁ t₂ : ℤ → R} (ht : ∀ j, P j → t₁ j = t₂ j) :
    op.value 0 t₁ = op.value 0 t₂ := by
  cases op <;> simp_all [BSSOp.ReadsOutside]

/-- Straight-line indexed pass applying `f (n - 1), ..., f 0`. -/
@[expose] def natPass {R : Type*} (n : ℕ) (f : ℕ → BSSOp R) : List (BSSOp R) :=
  match n with | 0 => [] | k + 1 => f k :: natPass k f

@[simp, grind =] lemma natPass_zero {R : Type*} (f : ℕ → BSSOp R) :
    natPass 0 f = [] := rfl

@[simp, grind =] lemma natPass_succ {R : Type*} (n : ℕ) (f : ℕ → BSSOp R) :
    natPass (n + 1) f = f n :: natPass n f := rfl

/-- Any cell `i` outside the destinations `(f k).dst` (`k < n`) is unchanged by `natPass n f`. -/
lemma foldOps_natPass_of_ne {R : Type*} [Ring R] (n : ℕ) (f : ℕ → BSSOp R) (t : ℤ → R)
    (i : ℤ) (hne : ∀ k < n, (f k).dst ≠ i) : foldOps 0 (natPass n f) t i = t i := by
  induction n generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [natPass_succ, foldOps_cons, ih ((f m).apply 0 t) (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)),
      BSSOp.apply_of_ne _ _ _ (by simpa using (hne m (Nat.lt_succ_self m)).symm)]

/-- Evaluation of `foldOps 0 (natPass n f) t i` at the unique destination `(f k).dst = i`
when all destinations are injective and read only outside destinations (`P`). -/
lemma foldOps_natPass_of_eq {R : Type*} [Ring R] (n : ℕ) (f : ℕ → BSSOp R)
    (P : ℤ → Prop) (t : ℤ → R) (i : ℤ)
    (hinj : ∀ a < n, ∀ b < n, (f a).dst = (f b).dst → a = b)
    (hw : ∀ a < n, ¬ P (f a).dst)
    (hr : ∀ a < n, (f a).ReadsOutside P) {k : ℕ} (hk : k < n) (hdst : (f k).dst = i) :
    foldOps 0 (natPass n f) t i = (f k).value 0 t := by
  induction n generalizing t with
  | zero => omega
  | succ m ih =>
    rw [natPass_succ, foldOps_cons]
    by_cases hkm : k = m
    · rw [hkm, foldOps_natPass_of_ne m f _ i
          (fun j hj hjeq ↦ by
            have hjk := hinj j (Nat.lt_succ_of_lt hj) m (Nat.lt_succ_self m)
              (hjeq.trans (hkm ▸ hdst).symm)
            omega),
        ← hkm, ← hdst, BSSOp.apply_zero_self]
    · have hklt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      rw [ih ((f m).apply 0 t)
        (fun a ha b hb hab ↦ hinj a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb) hab)
        (fun a ha ↦ hw a (Nat.lt_succ_of_lt ha)) (fun a ha ↦ hr a (Nat.lt_succ_of_lt ha)) hklt]
      exact BSSOp.value_congr (hr k hk) fun j hj ↦
        BSSOp.apply_of_ne _ _ _ (fun hjeq ↦ hw m (Nat.lt_succ_self m) (by simpa [hjeq] using hj))

/-- Copy cells `0, ..., m - 1` into negative scratch cells `-1, ..., -m`. -/
@[expose] def saveNegPass {R : Type*} (m : ℕ) : List (BSSOp R) :=
  natPass m (fun k ↦ BSSOp.copy (-((k : ℤ) + 1)) (k : ℤ))

/-- Definitional unfolding lemma for `saveNegPass`. -/
lemma saveNegPass_def {R : Type*} (m : ℕ) :
    saveNegPass (R := R) m = natPass m (fun k ↦ BSSOp.copy (-((k : ℤ) + 1)) (k : ℤ)) := rfl

/-- Effect of `saveNegPass m` on cell `i`. -/
@[simp, grind =] lemma foldOps_saveNegPass {R : Type*} [Ring R] (m : ℕ) (t : ℤ → R) (i : ℤ) :
    foldOps 0 (saveNegPass m) t i =
      if -(m : ℤ) ≤ i ∧ i < 0 then t ((-i - 1).toNat : ℤ) else t i := by
  by_cases hi : -(m : ℤ) ≤ i ∧ i < 0
  · rw [ite_eq_left hi, saveNegPass_def]
    exact (foldOps_natPass_of_eq m (fun k ↦ BSSOp.copy (-((k : ℤ) + 1)) (k : ℤ)) (fun j ↦ 0 ≤ j)
      t i (fun a _ b _ hab ↦ by simp at hab; omega)
      (fun a _ ↦ by simp; omega) (fun _ _ ↦ by simp) (k := (-i - 1).toNat) (by omega)
      (by simp; omega)).trans (by simp)
  · rw [ite_eq_right hi, saveNegPass_def]
    exact foldOps_natPass_of_ne m (fun k ↦ BSSOp.copy (-((k : ℤ) + 1)) (k : ℤ)) t i
      (fun k hk hdst ↦ by simp at hdst; omega)

/-- Zero out `m` contiguous tape cells starting at `start`. -/
@[expose] def zeroRangePass {R : Type*} [Ring R] (start : ℤ) (m : ℕ) : List (BSSOp R) :=
  natPass m (fun k ↦ BSSOp.const (start + (k : ℤ)) 0)

/-- Definitional unfolding lemma for `zeroRangePass`. -/
lemma zeroRangePass_def {R : Type*} [Ring R] (start : ℤ) (m : ℕ) :
    zeroRangePass (R := R) start m = natPass m (fun k ↦ BSSOp.const (start + (k : ℤ)) 0) := rfl

/-- Effect of `zeroRangePass start m` on cell `i`. -/
@[simp, grind =] lemma foldOps_zeroRangePass {R : Type*} [Ring R] (start : ℤ) (m : ℕ)
    (t : ℤ → R) (i : ℤ) :
    foldOps 0 (zeroRangePass start m) t i =
      if start ≤ i ∧ i < start + (m : ℤ) then 0 else t i := by
  by_cases hi : start ≤ i ∧ i < start + (m : ℤ)
  · rw [ite_eq_left hi, zeroRangePass_def]
    exact foldOps_natPass_of_eq m _ (fun j ↦ ¬ (start ≤ j ∧ j < start + (m : ℤ))) t i
      (fun a _ b _ hab ↦ by simp at hab; omega)
      (fun a ha h ↦ h ⟨by simp, by simp; omega⟩)
      (fun _ _ ↦ by simp) (k := (i - start).toNat) (by omega) (by simp; omega)
  · rw [ite_eq_right hi, zeroRangePass_def]
    exact foldOps_natPass_of_ne m _ t i (fun k hk hdst ↦ by simp at hdst; omega)

end PrefixAndPasses

section Reindexing

private def restorePermPass {R : Type*} [Ring R] {m n : ℕ} (σ : Fin m ≃ Fin n) : List (BSSOp R) :=
  natPass n (fun k ↦ if hk : k < n then
    BSSOp.copy (k : ℤ) (-(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1)) else BSSOp.const (k : ℤ) 0)

private def reindexOps {R : Type*} [Ring R] {m n : ℕ} (σ : Fin m ≃ Fin n) : List (BSSOp R) :=
  saveNegPass m ++ zeroRangePass 0 m ++ restorePermPass σ ++ zeroRangePass (-(m : ℤ)) m

private lemma foldOps_reindexOps {R : Type*} [Ring R] {m n : ℕ} (σ : Fin m ≃ Fin n)
    (z : Fin m → R) :
    foldOps 0 (reindexOps σ) (initTape z) = initTape (z ∘ σ.symm) := by
  funext i; simp only [reindexOps, foldOps_append, foldOps_zeroRangePass]
  have hneg_iff : -(m : ℤ) ≤ i ∧ i < -(m : ℤ) + (m : ℤ) ↔ -(m : ℤ) ≤ i ∧ i < 0 := by omega
  by_cases hneg : -(m : ℤ) ≤ i ∧ i < 0
  · rw [ite_eq_left (hneg_iff.mpr hneg), initTape_of_lt_zero _ hneg.2]
  · rw [ite_eq_right (mt hneg_iff.mp hneg)]
    let fperm : ℕ → BSSOp R := fun k ↦ if hk : k < n then
      BSSOp.copy (k : ℤ) (-(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1)) else BSSOp.const (k : ℤ) 0
    have hperm_dst : ∀ k, (fperm k).dst = (k : ℤ) := fun k ↦ by dsimp [fperm]; split_ifs <;> rfl
    by_cases hpos : 0 ≤ i ∧ i < (n : ℤ)
    · rw [initTape_def, dite_eq_left hpos]; set k := i.toNat; have hk : k < n := by omega
      change foldOps 0 (natPass n fperm) _ i = (z ∘ σ.symm) ⟨k, hk⟩
      rw [foldOps_natPass_of_eq n fperm (fun j ↦ j < 0) _ i
        (fun a _ b _ hab ↦ by rw [hperm_dst, hperm_dst] at hab; omega)
        (fun a _ ↦ by rw [hperm_dst]; omega)
        (fun a _ ↦ by
          dsimp [fperm]
          split_ifs
          simp; omega)
        (k := k) hk (by rw [hperm_dst]; omega)]
      dsimp [fperm]; simp only [dite_eq_left hk, BSSOp.value_copy, zero_add,
        foldOps_zeroRangePass, foldOps_saveNegPass]
      rw [ite_eq_right (show ¬ (0 ≤ -(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1) ∧
          -(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1) < (m : ℤ)) by omega),
        ite_eq_left (show -(m : ℤ) ≤ -(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1) ∧
          -(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1) < 0 by omega)]
      have hidx : (-(-(((σ.symm ⟨k, hk⟩).1 : ℤ) + 1)) - 1).toNat = (σ.symm ⟨k, hk⟩).1 := by
        omega
      rw [hidx, initTape_coe_fin]
    · change foldOps 0 (natPass n fperm) _ i = initTape (z ∘ σ.symm) i
      rw [foldOps_natPass_of_ne n fperm _ i (fun k hk hdst ↦ by rw [hperm_dst] at hdst; omega),
        foldOps_zeroRangePass, foldOps_saveNegPass]
      by_cases hm : 0 ≤ i ∧ i < (m : ℤ)
      · rw [ite_eq_left (by omega), initTape_def, dite_eq_right hpos]
      · rw [ite_eq_right (by omega), ite_eq_right hneg,
          initTape_def, dite_eq_right hm, initTape_def, dite_eq_right hpos]

private noncomputable def reindexInput {R : Type*} [Ring R] {m n K : ℕ}
    (σ : Fin m ≃ Fin n) (M : BSSMachine R n K) : BSSMachine R m K :=
  mkGraphMachine (.inl ⟨0, Nat.zero_lt_succ _⟩)
    (prefixNode (reindexOps σ) M.start (liftNode M id (fun _ ↦ .output)))

private lemma eval_reindexInput {R : Type*} [Ring R] [LinearOrder R] {m n K : ℕ}
    (σ : Fin m ≃ Fin n) (M : BSSMachine R n K) (z : Fin m → R) :
    (reindexInput σ M).eval z = M.eval (z ∘ σ.symm) := by
  let body := liftNode M id (fun _ ↦ .output)
  let M' : BSSMachine R m K :=
    mkGraphMachine (.inl ⟨0, Nat.zero_lt_succ _⟩) (prefixNode (reindexOps σ) M.start body)
  change M'.eval z = M.eval (z ∘ σ.symm)
  let Rel : BSSConfig R M.numNodes → BSSConfig R M'.numNodes → Prop :=
    fun cfg cfg' ↦ cfg' = mkGraphConfig (σ := PrefixState (reindexOps (R := R) σ).length
      (Fin M.numNodes)) (.inr cfg.node) cfg.head cfg.tape
  have hsim := simulation_runFrom M M' Rel (fun a b ↦ a = b) (by
    intro cfg cfg' hrel; subst hrel; refine ⟨fun out hs ↦ ?_, fun cfg₁ hs ↦ ?_⟩
    · obtain ⟨hnode, rfl⟩ := (step_eq_inl_iff M cfg out).mp hs
      exact ⟨1, _, BSSMachine.runFrom_succ_of_step_inl M' 0
        (step_mkGraphMachine_of_output (by simp [prefixNode, body, hnode])), rfl⟩
    · exact ⟨1, mkGraphConfig (σ := PrefixState (reindexOps (R := R) σ).length (Fin M.numNodes))
          (.inr cfg₁.node) cfg₁.head cfg₁.tape, le_refl 1,
        reachesIn_one M' (step_mkGraphMachine_liftNode (N := n) (N' := m) (K := K) (K' := K) M
          Sum.inr (fun _ ↦ .output)
          (start := .inl ⟨0, Nat.zero_lt_succ _⟩)
          (nodes := prefixNode (reindexOps σ) M.start body)
          (fun q ↦ by simp only [prefixNode, body, liftNode]; cases M.nodes q <;> rfl) hs), rfl⟩)
  have hpre : BSSReachesIn M' ((reindexOps (R := R) σ).length + 1)
      (M'.initConfig z)
      (mkGraphConfig (σ := PrefixState (reindexOps (R := R) σ).length (Fin M.numNodes))
        (.inr M.start) 0 (initTape (z ∘ σ.symm))) := by
    have hpre₀ := prefix_run_reaches (R := R) (N := m) (K := K)
      (reindexOps (R := R) σ) M.start body (initTape z)
    rwa [foldOps_reindexOps (R := R) σ z] at hpre₀
  ext out; simp only [BSSMachine.mem_eval_iff, BSSMachine.runSteps_def]
  exact ⟨fun ⟨k, hk⟩ ↦
      let ⟨_, hk''⟩ := (reachesIn_runFrom_some_iff M' hpre k out).mp hk
      let ⟨n₀, _, hn₀, heq⟩ := (hsim (M.initConfig (z ∘ σ.symm)) _ rfl).2 _ out hk''
      ⟨n₀, heq ▸ hn₀⟩,
    fun ⟨n₀, hn₀⟩ ↦
      let ⟨k, out', hk', heq⟩ := (hsim (M.initConfig (z ∘ σ.symm)) _ rfl).1 n₀ out hn₀
      ⟨(reindexOps σ).length + 1 + k, by
        rw [reachesIn_runFrom_add M' hpre k]; exact heq ▸ hk'⟩⟩

private lemma reindex_eval_iff {R : Type*} [Ring R] [LinearOrder R] {m n K : ℕ}
    (σ : Fin m ≃ Fin n) (P : ((Fin n → R) → Part (Fin K → R)) → Prop) :
    (∃ M : BSSMachine R n K, P (fun y ↦ M.eval y)) ↔
      (∃ M : BSSMachine R m K, P (fun z ↦ M.eval (z ∘ σ))) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨reindexInput σ M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨reindexInput σ.symm M, ?_⟩⟩
  · have h : (fun z ↦ (reindexInput σ M).eval (z ∘ σ)) = (fun y ↦ M.eval y) :=
      funext fun z ↦ by rw [eval_reindexInput]; congr 1; ext i; simp
    rwa [h]
  · have h : (fun y ↦ (reindexInput σ.symm M).eval y) = (fun z ↦ M.eval (z ∘ σ)) :=
      funext fun y ↦ by rw [eval_reindexInput, Equiv.symm_symm]
    rwa [h]

/-- BSS-decidability on `ι → R` is invariant under reindexing along any equivalence
`e : ι ≃ Fin n`. -/
theorem isBSSDecidableOn_iff_equiv {R : Type*} [Ring R] [LinearOrder R] {ι : Type*} [Fintype ι]
    {n : ℕ} (e : ι ≃ Fin n) (A : Set (ι → R)) :
    IsBSSDecidableOn A ↔ IsBSSDecidable ((fun y : Fin n → R ↦ y ∘ e) ⁻¹' A) := by
  let σ : Fin (Fintype.card ι) ≃ Fin n := (Fintype.equivFin ι).symm.trans e
  have hcomp : ∀ z : Fin n → R, (z ∘ σ) ∘ Fintype.equivFin ι = z ∘ e :=
    fun z ↦ funext fun i ↦ by simp [σ]
  have hinv₁ : ∀ x : Fin (Fintype.card ι) → R, (x ∘ σ.symm) ∘ σ = x :=
    fun x ↦ funext fun i ↦ by simp
  rw [isBSSDecidableOn_iff, isBSSDecidable_iff_exists_eval, isBSSDecidable_iff_exists_eval]
  symm
  change (∃ M : BSSMachine R n 1,
      (∀ z ∈ (fun y : Fin n → R ↦ y ∘ e) ⁻¹' A,
        (fun _ : Fin 1 ↦ (1 : R)) ∈ (fun y ↦ M.eval y) z) ∧
      (∀ z ∉ (fun y : Fin n → R ↦ y ∘ e) ⁻¹' A,
        (fun _ : Fin 1 ↦ (0 : R)) ∈ (fun y ↦ M.eval y) z)) ↔ _
  rw [reindex_eval_iff σ (fun ev ↦
      (∀ z ∈ (fun y : Fin n → R ↦ y ∘ e) ⁻¹' A, (fun _ : Fin 1 ↦ (1 : R)) ∈ ev z) ∧
      (∀ z ∉ (fun y : Fin n → R ↦ y ∘ e) ⁻¹' A, (fun _ : Fin 1 ↦ (0 : R)) ∈ ev z))]
  refine exists_congr fun M ↦ and_congr ?_ ?_ <;>
    exact ⟨fun h x hx ↦ by
        have h1 := h (x ∘ σ.symm) (by
          rw [Set.mem_preimage, ← hcomp (x ∘ σ.symm), hinv₁]; exact hx)
        dsimp only at h1; rwa [hinv₁] at h1,
      fun h z hz ↦ by
        exact h (z ∘ σ) (by rw [Set.mem_preimage, hcomp]; exact hz)⟩

/-- BSS-semidecidability on `ι → R` is invariant under reindexing along any equivalence
`e : ι ≃ Fin n`. -/
theorem isBSSSemidecidableOn_iff_equiv {R : Type*} [Ring R] [LinearOrder R] {ι : Type*}
    [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (A : Set (ι → R)) :
    IsBSSSemidecidableOn A ↔ IsBSSSemidecidable ((fun y : Fin n → R ↦ y ∘ e) ⁻¹' A) := by
  let σ : Fin (Fintype.card ι) ≃ Fin n := (Fintype.equivFin ι).symm.trans e
  have hcomp : ∀ z : Fin n → R, (z ∘ σ) ∘ Fintype.equivFin ι = z ∘ e :=
    fun z ↦ funext fun i ↦ by simp [σ]
  have hinv₁ : ∀ x : Fin (Fintype.card ι) → R, (x ∘ σ.symm) ∘ σ = x :=
    fun x ↦ funext fun i ↦ by simp
  rw [isBSSSemidecidableOn_iff, isBSSSemidecidable_iff, isBSSSemidecidable_iff]
  symm
  change (∃ M : BSSMachine R n 0,
      ∀ z, ((fun y ↦ M.eval y) z).Dom ↔ z ∈ (fun y : Fin n → R ↦ y ∘ e) ⁻¹' A) ↔ _
  rw [reindex_eval_iff σ (fun ev ↦ ∀ z, (ev z).Dom ↔ z ∈ (fun y : Fin n → R ↦ y ∘ e) ⁻¹' A)]
  refine exists_congr fun M ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have h1 := h (x ∘ σ.symm)
    change (M.eval ((x ∘ σ.symm) ∘ σ)).Dom ↔ (x ∘ σ.symm) ∘ e ∈ A at h1
    rw [hinv₁, ← hcomp (x ∘ σ.symm), hinv₁] at h1
    exact h1
  · have h1 := h (z ∘ σ)
    change (M.eval (z ∘ σ)).Dom ↔ (z ∘ σ) ∘ Fintype.equivFin ι ∈ A at h1
    rw [hcomp] at h1
    exact h1

end Reindexing

section StraightLine

/-- Compile a straight-line sequence of elementary operations `ops : List (BSSOp R)` into a
single-pass `BSSMachine R N K` executing `ops` sequentially from head `0` and halting. -/
@[expose] def BSSMachine.ofOps {R : Type*} (N K : ℕ) (ops : List (BSSOp R)) :
    BSSMachine R N K where
  numNodes := ops.length + 1
  start := ⟨0, Nat.zero_lt_succ ops.length⟩
  nodes q :=
    if hq : q.1 < ops.length then .compute (ops[q.1]'hq) ⟨q.1 + 1, Nat.succ_lt_succ hq⟩
    else .output

private def ofOpsCfg {R : Type*} (N K : ℕ) (ops : List (BSSOp R)) (k : ℕ) (hk : k < ops.length + 1)
    (t : ℤ → R) : BSSConfig R (BSSMachine.ofOps N K ops).numNodes := ⟨⟨k, hk⟩, 0, t⟩

/-- Executing `BSSMachine.ofOps N K ops` for `ops.length + 1` steps on input `x` halts with the
first `K` cells of `ops.foldl (fun t op ↦ op.apply 0 t) (initTape x)`. -/
theorem BSSMachine.runSteps_ofOps {R : Type*} [Ring R] [LinearOrder R] (N K : ℕ)
    (ops : List (BSSOp R)) (x : Fin N → R) :
    (BSSMachine.ofOps N K ops).runSteps (ops.length + 1) x =
      some (fun j : Fin K ↦ ops.foldl (fun t op ↦ op.apply 0 t) (initTape x) (j.1 : ℤ)) := by
  suffices ∀ d k (hdk : d + k = ops.length) (t : ℤ → R),
      (BSSMachine.ofOps N K ops).runFrom (d + 1) (ofOpsCfg N K ops k (by omega) t) =
        some (fun j : Fin K ↦ (ops.drop k).foldl (fun tape op ↦ op.apply 0 tape) t (j.1 : ℤ)) by
    exact this ops.length 0 (by simp) (initTape x)
  intro d; induction d with
  | zero =>
    intro k hk t
    have hk' : k = ops.length := by omega
    subst hk'
    have hnd : (BSSMachine.ofOps N K ops).nodes (ofOpsCfg N K ops ops.length (by omega) t).node =
        .output := by
      simp [BSSMachine.ofOps, ofOpsCfg]
    rw [(BSSMachine.ofOps N K ops).runFrom_succ_of_step_inl 0
      (BSSMachine.step_of_output _ _ hnd)]
    simp [ofOpsCfg]
  | succ d ih =>
    intro k hdk t; have hk : k < ops.length := by omega
    have hnd : (BSSMachine.ofOps N K ops).nodes (ofOpsCfg N K ops k (by omega) t).node =
        .compute (ops[k]'hk) ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
      simp [BSSMachine.ofOps, ofOpsCfg, dite_eq_left hk]
    rw [show d + 1 + 1 = (d + 1) + 1 from rfl,
      (BSSMachine.ofOps N K ops).runFrom_succ_of_step_inr (d + 1)
        (BSSMachine.step_of_compute _ _ hnd)]
    rw [List.drop_eq_getElem_cons hk, List.foldl_cons]
    exact ih (k + 1) (by omega) _

/-- The partial evaluation `(BSSMachine.ofOps N K ops).eval x` halts with the folded tape
output of `ops`. -/
theorem BSSMachine.eval_ofOps {R : Type*} [Ring R] [LinearOrder R] (N K : ℕ)
    (ops : List (BSSOp R)) (x : Fin N → R) :
    (fun j : Fin K ↦ ops.foldl (fun t op ↦ op.apply 0 t) (initTape x) (j.1 : ℤ)) ∈
      (BSSMachine.ofOps N K ops).eval x :=
  ((BSSMachine.ofOps N K ops).mem_eval_iff x _).mpr
    ⟨ops.length + 1, BSSMachine.runSteps_ofOps N K ops x⟩

/-- Any straight-line operation list `ops : List (BSSOp R)` defines a BSS-computable function
`(Fin N → R) → (Fin K → R)`. -/
theorem IsBSSComputable.ofOps {R : Type*} [Ring R] [LinearOrder R] (N K : ℕ)
    (ops : List (BSSOp R)) :
    IsBSSComputable
      (fun x : Fin N → R ↦ fun j : Fin K ↦
        ops.foldl (fun t op ↦ op.apply 0 t) (initTape x) (j.1 : ℤ)) :=
  ⟨BSSMachine.ofOps N K ops, BSSMachine.eval_ofOps N K ops⟩

end StraightLine

end PaperLib.Computability
