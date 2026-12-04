module

public import PaperLib.Computability.TMComputable.FinitaryTM
public import PaperLib.Dynamics.FixedPoint.BooleanNetwork.Dynamics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Bounded-Time Turing Machine Simulation by Threshold Boolean Networks

This module formalizes the bounded-time simulation of deterministic single-tape finitary Turing
machines (`FinitaryTM n`) by explicit bipartite threshold Boolean networks (`ThresholdNetwork`)
under both parallel updating and a two-block block-sequential update schedule:

1. **Bipartite node architecture and network weights**: `PaperLib.Dynamics.TuringNode`, separating
   the configuration layer (`st`, `hd`, `tp`) and the rule layer (`fire`, `haltLatch`, `hhd`,
   `pres`), with explicit finiteness (`Fintype`), layer finsets (`turingConfigLayer`,
   `turingRuleLayer`), and integer weights in `{-1, 0, 1, 2}` and thresholds in `{1, 2, 3}`
   (`PaperLib.Dynamics.turingWeight`, `PaperLib.Dynamics.turingThreshold`,
   `PaperLib.Dynamics.turingNetwork`).
2. **Exact evaluation and canonical configuration encoding**: coordinatewise evaluation laws on the
   rule and configuration layers (`PaperLib.Dynamics.turingNetwork_eval_fire_true`,
   `PaperLib.Dynamics.turingNetwork_eval_fire_false`,
   `PaperLib.Dynamics.turingNetwork_eval_haltLatch`, `PaperLib.Dynamics.turingNetwork_eval_hhd`,
   `PaperLib.Dynamics.turingNetwork_eval_pres`,
   `PaperLib.Dynamics.turingNetwork_eval_config_eq_true_iff`), layer decoupling, and the canonical
   encoding `PaperLib.Dynamics.turingEncode`.
3. **Single-step and multi-step trajectory correspondence**: exact agreement of two parallel
   steps (`((parallelSchedule _).globalTransition N.eval)^[2]`) and one block-sequential step
   (`(turingSchedule n T).globalTransition N.eval`) with `M.step` for all head positions `< T`
   (`PaperLib.Dynamics.turingNetwork_iterate_two_turingEncode`,
   `PaperLib.Dynamics.globalTransition_turingSchedule_turingEncode`), multi-step trajectory
   agreement up to horizon `T` (`PaperLib.Dynamics.turingNetwork_iterate_two_mul_evalSteps`,
   `PaperLib.Dynamics.iterate_turingSchedule_evalSteps`), halting readout at `st .halt`,
   fixed-point persistence once halted, and explicit halting and non-halting `1`-work-state
   witnesses (`PaperLib.Dynamics.turingNetwork_finitaryHaltTM`,
   `PaperLib.Dynamics.turingNetwork_finitaryLoopTM`).

## Main declarations

- `PaperLib.Dynamics.TuringNode`, `PaperLib.Dynamics.TuringNode.equivSum`,
  `PaperLib.Dynamics.TuringNode.isConfigLayer`, `PaperLib.Dynamics.turingConfigLayer`,
  `PaperLib.Dynamics.turingRuleLayer`
- `PaperLib.Dynamics.turingWeight`, `PaperLib.Dynamics.turingThreshold`,
  `PaperLib.Dynamics.turingNetwork`, `PaperLib.Dynamics.turingWeight_mem`,
  `PaperLib.Dynamics.turingThreshold_mem`, `PaperLib.Dynamics.turingSchedule`,
  `PaperLib.Dynamics.isBlockSequential_turingSchedule`, `PaperLib.Dynamics.turingEncode`
- `PaperLib.Dynamics.turingNetwork_iterate_two_turingEncode`,
  `PaperLib.Dynamics.globalTransition_parallelSchedule_iterate_two_turingEncode`,
  `PaperLib.Dynamics.globalTransition_turingSchedule_turingEncode`,
  `PaperLib.Dynamics.turingNetwork_iterate_two_mul_evalSteps`,
  `PaperLib.Dynamics.iterate_parallelSchedule_turingNetwork_two_mul_evalSteps`,
  `PaperLib.Dynamics.iterate_turingSchedule_evalSteps`,
  `PaperLib.Dynamics.haltsInSteps_iff_turingNetwork_parallel`,
  `PaperLib.Dynamics.haltsInSteps_iff_turingNetwork_turingSchedule`,
  `PaperLib.Dynamics.isFixedPt_turingNetwork_of_haltsInSteps`,
  `PaperLib.Dynamics.turingNetwork_finitaryHaltTM`,
  `PaperLib.Dynamics.turingNetwork_finitaryLoopTM`

## References

- F. Robert, *Discrete Iterations*, Springer Berlin Heidelberg, 1986.
  DOI: `10.1007/978-3-642-61607-5`.
- H. T. Siegelmann and E. D. Sontag, *Turing computability with neural nets*,
  Applied Mathematics Letters 4 (1991), no. 6, 77–80.
  DOI: `10.1016/0893-9659(91)90080-f`.
-/

public section

namespace PaperLib.Dynamics

/-! ### Bipartite Turing Node Architecture -/

section TuringNode

/-- Node type `V_{n, T}` of the two-layer threshold Boolean network simulating an `n`-work-state
finitary Turing machine over horizon `T`, partitioned into configuration-layer nodes (`st`, `hd`,
`tp`) and rule-layer nodes (`fire`, `haltLatch`, `hhd`, `pres`). -/
inductive TuringNode (n T : ℕ) : Type
  /-- Indicator node for control state `q : FinitaryTMState n`. -/
  | st : FinitaryTMState n → TuringNode n T
  /-- Indicator node for tape head cell `c < T + 1`. -/
  | hd : Fin (T + 1) → TuringNode n T
  /-- Tape content node for cell `c < T + 1`. -/
  | tp : Fin (T + 1) → TuringNode n T
  /-- Transition-firing node for work state `i`, head cell `c`, and scanned bit `b`. -/
  | fire : Fin n → Fin (T + 1) → Bool → TuringNode n T
  /-- Halt-state preservation latch node. -/
  | haltLatch : TuringNode n T
  /-- Halt-head preservation latch node for cell `c < T + 1`. -/
  | hhd : Fin (T + 1) → TuringNode n T
  /-- Tape-preservation latch node for cell `c < T + 1`. -/
  | pres : Fin (T + 1) → TuringNode n T
  deriving DecidableEq, Repr

namespace TuringNode

/-- Default `TuringNode n T` inhabitant `.haltLatch`. -/
instance instInhabited {n T : ℕ} : Inhabited (TuringNode n T) :=
  ⟨.haltLatch⟩

/-- `TuringNode n T` has at least two distinct nodes (`.st .halt` and `.haltLatch`). -/
@[expose]
instance instNontrivial {n T : ℕ} : Nontrivial (TuringNode n T) :=
  ⟨⟨.st .halt, .haltLatch, fun h ↦ by cases h⟩⟩

/-- Canonical sum-type representation of `TuringNode n T` used to synthesize finiteness. -/
@[expose]
def equivSum (n T : ℕ) :
    TuringNode n T ≃
      FinitaryTMState n ⊕ Fin (T + 1) ⊕ Fin (T + 1) ⊕
        (Fin n × Fin (T + 1) × Bool) ⊕ Unit ⊕ Fin (T + 1) ⊕ Fin (T + 1) where
  toFun
    | .st q => Sum.inl q
    | .hd c => Sum.inr (Sum.inl c)
    | .tp c => Sum.inr (Sum.inr (Sum.inl c))
    | .fire i c b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, c, b))))
    | .haltLatch => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .hhd c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
    | .pres c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))))
  invFun
    | Sum.inl q => .st q
    | Sum.inr (Sum.inl c) => .hd c
    | Sum.inr (Sum.inr (Sum.inl c)) => .tp c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, c, b)))) => .fire i c b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .haltLatch
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))) => .hhd c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))) => .pres c
  left_inv u := by cases u <;> rfl
  right_inv x := by
    rcases x with q | c | c | ⟨i, c, b⟩ | ⟨⟩ | c | c <;> rfl

/-- Finite type instance on `TuringNode n T` transported from its sum decomposition. -/
instance instFintype {n T : ℕ} : Fintype (TuringNode n T) :=
  Fintype.ofEquiv _ (equivSum n T).symm

/-- Layer classifier on `TuringNode n T`, returning `true` on configuration-layer nodes
(`st`, `hd`, `tp`) and `false` on rule-layer nodes (`fire`, `haltLatch`, `hhd`, `pres`). -/
@[expose]
def isConfigLayer {n T : ℕ} : TuringNode n T → Bool
  | .st _ => true
  | .hd _ => true
  | .tp _ => true
  | .fire _ _ _ => false
  | .haltLatch => false
  | .hhd _ => false
  | .pres _ => false

@[simp, grind =] lemma isConfigLayer_st {n T : ℕ} (q : FinitaryTMState n) :
    (TuringNode.st q : TuringNode n T).isConfigLayer = true := rfl

@[simp, grind =] lemma isConfigLayer_hd {n T : ℕ} (c : Fin (T + 1)) :
    (TuringNode.hd c : TuringNode n T).isConfigLayer = true := rfl

@[simp, grind =] lemma isConfigLayer_tp {n T : ℕ} (c : Fin (T + 1)) :
    (TuringNode.tp c : TuringNode n T).isConfigLayer = true := rfl

@[simp, grind =] lemma isConfigLayer_fire {n T : ℕ} (i : Fin n) (c : Fin (T + 1)) (b : Bool) :
    (TuringNode.fire i c b : TuringNode n T).isConfigLayer = false := rfl

@[simp, grind =] lemma isConfigLayer_haltLatch {n T : ℕ} :
    (TuringNode.haltLatch : TuringNode n T).isConfigLayer = false := rfl

@[simp, grind =] lemma isConfigLayer_hhd {n T : ℕ} (c : Fin (T + 1)) :
    (TuringNode.hhd c : TuringNode n T).isConfigLayer = false := rfl

@[simp, grind =] lemma isConfigLayer_pres {n T : ℕ} (c : Fin (T + 1)) :
    (TuringNode.pres c : TuringNode n T).isConfigLayer = false := rfl

end TuringNode

/-- The configuration-layer vertex block `C_{n, T} ⊆ TuringNode n T`. -/
@[expose]
def turingConfigLayer (n T : ℕ) : Finset (TuringNode n T) :=
  Finset.univ.filter fun u ↦ u.isConfigLayer = true

/-- Membership characterization for `PaperLib.Dynamics.turingConfigLayer`. -/
@[simp, grind =]
theorem mem_turingConfigLayer_iff {n T : ℕ} (u : TuringNode n T) :
    u ∈ turingConfigLayer n T ↔ u.isConfigLayer = true := by
  simp [turingConfigLayer]

/-- The rule-layer vertex block `R_{n, T} ⊆ TuringNode n T`. -/
@[expose]
def turingRuleLayer (n T : ℕ) : Finset (TuringNode n T) :=
  Finset.univ.filter fun u ↦ u.isConfigLayer = false

/-- Membership characterization for `PaperLib.Dynamics.turingRuleLayer`. -/
@[simp, grind =]
theorem mem_turingRuleLayer_iff {n T : ℕ} (u : TuringNode n T) :
    u ∈ turingRuleLayer n T ↔ u.isConfigLayer = false := by
  simp [turingRuleLayer]

/-- The configuration layer and rule layer are disjoint. -/
theorem disjoint_turingConfigLayer_turingRuleLayer (n T : ℕ) :
    Disjoint (turingConfigLayer n T) (turingRuleLayer n T) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_turingConfigLayer_iff] at hu1
  rw [mem_turingRuleLayer_iff] at hu2
  rw [hu1] at hu2
  cases hu2

/-- `turingConfigLayer n T` is nonempty (containing `.st .halt`). -/
theorem turingConfigLayer_nonempty (n T : ℕ) : (turingConfigLayer n T).Nonempty :=
  ⟨.st .halt, by simp⟩

/-- `turingRuleLayer n T` is nonempty (containing `.haltLatch`). -/
theorem turingRuleLayer_nonempty (n T : ℕ) : (turingRuleLayer n T).Nonempty :=
  ⟨.haltLatch, by simp⟩

end TuringNode

/-! ### Threshold Weights, Thresholds, and Schedule -/

section TuringNetworkDef

/-- Interaction weight matrix `W_M(u, v)` of the threshold Boolean network simulating `M` over
horizon `T`, where `turingWeight M T u v` is the weight of the influence of `v` on `u`. -/
@[expose]
def turingWeight {n : ℕ} (M : FinitaryTM n) (T : ℕ) (u v : TuringNode n T) : ℝ :=
  match u with
  | .fire i c true =>
    match v with
    | .st (.work i') => if i' = i then 1 else 0
    | .hd c' => if c' = c then 1 else 0
    | .tp c' => if c' = c then 1 else 0
    | _ => 0
  | .fire i c false =>
    match v with
    | .st (.work i') => if i' = i then 1 else 0
    | .hd c' => if c' = c then 1 else 0
    | .tp c' => if c' = c then -1 else 0
    | _ => 0
  | .haltLatch =>
    match v with
    | .st .halt => 1
    | _ => 0
  | .hhd c =>
    match v with
    | .st .halt => 1
    | .hd c' => if c' = c then 1 else 0
    | _ => 0
  | .pres c =>
    match v with
    | .tp c' => if c' = c then 2 else 0
    | .st .halt => 1
    | .hd c' => if c' = c then -1 else 0
    | _ => 0
  | .st q =>
    match v with
    | .haltLatch => if q = .halt then 1 else 0
    | .fire i _ b => if (M.trans i b).1 = q then 1 else 0
    | _ => 0
  | .hd c' =>
    match v with
    | .hhd c => if c = c' then 1 else 0
    | .fire i c b => if (M.trans i b).2.2.move c.1 = c'.1 then 1 else 0
    | _ => 0
  | .tp c =>
    match v with
    | .pres c' => if c' = c then 1 else 0
    | .fire i c' b => if c' = c ∧ (M.trans i b).2.1 = true then 1 else 0
    | _ => 0

@[simp, grind =] lemma turingWeight_fire_true_st_work {n T : ℕ} (M : FinitaryTM n) (i i' : Fin n)
    (c : Fin (T + 1)) :
    turingWeight M T (.fire i c true) (.st (.work i')) = if i' = i then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_fire_true_hd {n T : ℕ} (M : FinitaryTM n) (i : Fin n)
    (c c' : Fin (T + 1)) :
    turingWeight M T (.fire i c true) (.hd c') = if c' = c then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_fire_true_tp {n T : ℕ} (M : FinitaryTM n) (i : Fin n)
    (c c' : Fin (T + 1)) :
    turingWeight M T (.fire i c true) (.tp c') = if c' = c then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_fire_false_st_work {n T : ℕ} (M : FinitaryTM n) (i i' : Fin n)
    (c : Fin (T + 1)) :
    turingWeight M T (.fire i c false) (.st (.work i')) = if i' = i then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_fire_false_hd {n T : ℕ} (M : FinitaryTM n) (i : Fin n)
    (c c' : Fin (T + 1)) :
    turingWeight M T (.fire i c false) (.hd c') = if c' = c then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_fire_false_tp {n T : ℕ} (M : FinitaryTM n) (i : Fin n)
    (c c' : Fin (T + 1)) :
    turingWeight M T (.fire i c false) (.tp c') = if c' = c then -1 else 0 := rfl

@[simp, grind =] lemma turingWeight_haltLatch_st_halt {n T : ℕ} (M : FinitaryTM n) :
    turingWeight M T .haltLatch (.st .halt) = 1 := rfl

@[simp, grind =] lemma turingWeight_hhd_st_halt {n T : ℕ} (M : FinitaryTM n) (c : Fin (T + 1)) :
    turingWeight M T (.hhd c) (.st .halt) = 1 := rfl

@[simp, grind =] lemma turingWeight_hhd_hd {n T : ℕ} (M : FinitaryTM n) (c c' : Fin (T + 1)) :
    turingWeight M T (.hhd c) (.hd c') = if c' = c then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_pres_tp {n T : ℕ} (M : FinitaryTM n) (c c' : Fin (T + 1)) :
    turingWeight M T (.pres c) (.tp c') = if c' = c then 2 else 0 := rfl

@[simp, grind =] lemma turingWeight_pres_st_halt {n T : ℕ} (M : FinitaryTM n) (c : Fin (T + 1)) :
    turingWeight M T (.pres c) (.st .halt) = 1 := rfl

@[simp, grind =] lemma turingWeight_pres_hd {n T : ℕ} (M : FinitaryTM n) (c c' : Fin (T + 1)) :
    turingWeight M T (.pres c) (.hd c') = if c' = c then -1 else 0 := rfl

@[simp, grind =] lemma turingWeight_st_haltLatch {n T : ℕ} (M : FinitaryTM n)
    (q : FinitaryTMState n) :
    turingWeight M T (.st q) .haltLatch = if q = .halt then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_st_fire {n T : ℕ} (M : FinitaryTM n) (q : FinitaryTMState n)
    (i : Fin n) (c : Fin (T + 1)) (b : Bool) :
    turingWeight M T (.st q) (.fire i c b) = if (M.trans i b).1 = q then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_hd_hhd {n T : ℕ} (M : FinitaryTM n) (c' c : Fin (T + 1)) :
    turingWeight M T (.hd c') (.hhd c) = if c = c' then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_hd_fire {n T : ℕ} (M : FinitaryTM n) (c' : Fin (T + 1))
    (i : Fin n) (c : Fin (T + 1)) (b : Bool) :
    turingWeight M T (.hd c') (.fire i c b) =
      if (M.trans i b).2.2.move c.1 = c'.1 then 1 else 0 :=
  rfl

@[simp, grind =] lemma turingWeight_tp_pres {n T : ℕ} (M : FinitaryTM n) (c c' : Fin (T + 1)) :
    turingWeight M T (.tp c) (.pres c') = if c' = c then 1 else 0 := rfl

@[simp, grind =] lemma turingWeight_tp_fire {n T : ℕ} (M : FinitaryTM n) (c : Fin (T + 1))
    (i : Fin n) (c' : Fin (T + 1)) (b : Bool) :
    turingWeight M T (.tp c) (.fire i c' b) =
      if c' = c ∧ (M.trans i b).2.1 = true then 1 else 0 :=
  rfl

/-- All weights in `PaperLib.Dynamics.turingWeight M T` lie in `{-1, 0, 1, 2}`. -/
theorem turingWeight_mem {n : ℕ} (M : FinitaryTM n) (T : ℕ) (u v : TuringNode n T) :
    turingWeight M T u v ∈ ({(-1 : ℝ), 0, 1, 2} : Set ℝ) := by
  rcases u with q | c | c | ⟨i, c, _ | _⟩ | _ | c | c <;>
    rcases v with ⟨_ | q'⟩ | c' | c' | ⟨i', c'', b'⟩ | _ | c'' | c'' <;>
    dsimp only [turingWeight]
  all_goals try split_ifs
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num

/-- Every configuration-layer node receives zero weight outside the rule layer, and every rule-layer
node receives zero weight outside the configuration layer. -/
theorem turingWeight_eq_zero_of_same_layer {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {u v : TuringNode n T} (huv : u.isConfigLayer = v.isConfigLayer) :
    turingWeight M T u v = 0 := by
  rcases u with q | c | c | ⟨i, c, _ | _⟩ | _ | c | c <;>
    rcases v with q' | c' | c' | ⟨i', c'', b'⟩ | _ | c'' | c'' <;>
    simp at huv <;>
    rfl

/-- Activation thresholds `θ_M(u)` for the Turing-simulating threshold network. -/
@[expose]
def turingThreshold (n T : ℕ) : TuringNode n T → ℝ
  | .fire _ _ true => 3
  | .fire _ _ false => 2
  | .haltLatch => 1
  | .hhd _ => 2
  | .pres _ => 2
  | .st _ => 1
  | .hd _ => 1
  | .tp _ => 1

@[simp, grind =] lemma turingThreshold_fire_true (n T : ℕ) (i : Fin n) (c : Fin (T + 1)) :
    turingThreshold n T (.fire i c true) = 3 := rfl

@[simp, grind =] lemma turingThreshold_fire_false (n T : ℕ) (i : Fin n) (c : Fin (T + 1)) :
    turingThreshold n T (.fire i c false) = 2 := rfl

@[simp, grind =] lemma turingThreshold_haltLatch (n T : ℕ) :
    turingThreshold n T .haltLatch = 1 := rfl

@[simp, grind =] lemma turingThreshold_hhd (n T : ℕ) (c : Fin (T + 1)) :
    turingThreshold n T (.hhd c) = 2 := rfl

@[simp, grind =] lemma turingThreshold_pres (n T : ℕ) (c : Fin (T + 1)) :
    turingThreshold n T (.pres c) = 2 := rfl

@[simp, grind =] lemma turingThreshold_st (n T : ℕ) (q : FinitaryTMState n) :
    turingThreshold n T (.st q) = 1 := rfl

@[simp, grind =] lemma turingThreshold_hd (n T : ℕ) (c : Fin (T + 1)) :
    turingThreshold n T (.hd c) = 1 := rfl

@[simp, grind =] lemma turingThreshold_tp (n T : ℕ) (c : Fin (T + 1)) :
    turingThreshold n T (.tp c) = 1 := rfl

/-- All thresholds in `PaperLib.Dynamics.turingThreshold n T` lie in `{1, 2, 3}`. -/
theorem turingThreshold_mem (n T : ℕ) (u : TuringNode n T) :
    turingThreshold n T u ∈ ({(1 : ℝ), 2, 3} : Set ℝ) := by
  rcases u with _ | _ | _ | ⟨_, _, _ | _⟩ | _ | _ | _ <;> simp [turingThreshold]

/-- The bipartite threshold Boolean network `(W_M, θ_M)` simulating a finitary Turing machine `M`
over time horizon `T`. -/
@[expose]
def turingNetwork {n : ℕ} (M : FinitaryTM n) (T : ℕ) : ThresholdNetwork (TuringNode n T) where
  weight := turingWeight M T
  threshold := turingThreshold n T

@[simp, grind =] theorem turingNetwork_weight {n : ℕ} (M : FinitaryTM n) (T : ℕ) :
    (turingNetwork M T).weight = turingWeight M T := rfl

@[simp, grind =] theorem turingNetwork_threshold {n : ℕ} (M : FinitaryTM n) (T : ℕ) :
    (turingNetwork M T).threshold = turingThreshold n T := rfl

/-- The two-block schedule `β = (C_{n, T}, R_{n, T})` updating the configuration layer before the
rule layer. -/
@[expose]
def turingSchedule (n T : ℕ) : PeriodicSchedule (TuringNode n T) where
  blocks := [turingConfigLayer n T, turingRuleLayer n T]
  nonempty B hB := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact turingConfigLayer_nonempty n T
    · exact turingRuleLayer_nonempty n T

/-- The blocks of `PaperLib.Dynamics.turingSchedule n T` are
`[turingConfigLayer n T, turingRuleLayer n T]`. -/
theorem turingSchedule_blocks (n T : ℕ) :
    (turingSchedule n T).blocks = [turingConfigLayer n T, turingRuleLayer n T] :=
  rfl

/-- The two-layer schedule `PaperLib.Dynamics.turingSchedule n T` is block-sequential. -/
theorem isBlockSequential_turingSchedule (n T : ℕ) :
    (turingSchedule n T).IsBlockSequential := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · by_cases hu : u.isConfigLayer = true
    · exact ⟨turingConfigLayer n T, by simp [turingSchedule], (mem_turingConfigLayer_iff u).mpr hu⟩
    · have hu' : u.isConfigLayer = false := Bool.eq_false_iff.mpr hu
      exact ⟨turingRuleLayer n T, by simp [turingSchedule], (mem_turingRuleLayer_iff u).mpr hu'⟩
  · simp [turingSchedule, disjoint_turingConfigLayer_turingRuleLayer]

end TuringNetworkDef

/-! ### Exact Layer Evaluation Laws -/

section LayerEval

private lemma sum_eq_sum_of_support {V : Type*} [Fintype V]
    (w : V → ℝ) (x : V → Bool) {s : Finset V} (hs : ∀ j ∉ s, w j = 0) :
    (∑ j : V, if x j then w j else 0) = ∑ j ∈ s, if x j then w j else 0 := by
  refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
  simp [hs j hj]

private lemma heaviside_sum_sub_one_eq_true_iff {V : Type*} [Fintype V]
    (w : V → ℝ) (hw : ∀ j, w j = 0 ∨ w j = 1) (x : V → Bool) :
    heaviside ((∑ j : V, if x j then w j else 0) - 1) = true ↔
      ∃ j : V, x j = true ∧ w j = 1 := by
  rw [heaviside_eq_true_iff, sub_nonneg]
  have hnonneg : ∀ j : V, 0 ≤ if x j then w j else 0 := fun j ↦ by
    cases x j
    · simp
    · rcases hw j with h0 | h1
      · simp [h0]
      · simp [h1]
  constructor
  · intro hsum
    by_contra hnone
    push Not at hnone
    have hzero : (∑ j : V, if x j then w j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      cases hx : x j
      · rfl
      · rcases hw j with h0 | h1
        · simp [h0]
        · exact absurd h1 (hnone j hx)
    linarith
  · rintro ⟨j, hxj, hwj⟩
    have hterm : (if x j then w j else 0) = 1 := by simp [hxj, hwj]
    calc
      (1 : ℝ) = if x j then w j else 0 := hterm.symm
      _ ≤ ∑ k : V, if x k then w k else 0 :=
        Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)

private lemma configLayer_weight_zero_or_one {n T : ℕ} (M : FinitaryTM n)
    {u : TuringNode n T} (hu : u.isConfigLayer = true) (j : TuringNode n T) :
    turingWeight M T u j = 0 ∨ turingWeight M T u j = 1 := by
  cases u with
  | st q =>
    cases j <;> dsimp only [turingWeight]
    all_goals try split_ifs
    all_goals simp
  | hd c' =>
    cases j <;> dsimp only [turingWeight]
    all_goals try split_ifs
    all_goals simp
  | tp c =>
    cases j <;> dsimp only [turingWeight]
    all_goals try split_ifs
    all_goals simp
  | fire _ _ _ | haltLatch | hhd _ | pres _ => simp at hu

private lemma sum_three_fire_support {n T : ℕ} (M : FinitaryTM n)
    (x : TuringNode n T → Bool) (i : Fin n) (c : Fin (T + 1)) (b : Bool) :
    (∑ j : TuringNode n T, if x j then turingWeight M T (.fire i c b) j else 0) =
      ∑ j ∈ ({.st (.work i), .hd c, .tp c} : Finset (TuringNode n T)),
        if x j then turingWeight M T (.fire i c b) j else 0 := by
  refine sum_eq_sum_of_support _ x fun j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  cases b <;> rcases j with ⟨_ | i'⟩ | c' | c' | ⟨_, _, _⟩ | _ | _ | _ <;>
    dsimp only [turingWeight]
  · have hi : i' ≠ i := fun h ↦ hj.1 (by rw [h])
    simp [hi]
  · simp [mt (congrArg TuringNode.hd) hj.2.1]
  · simp [mt (congrArg TuringNode.tp) hj.2.2]
  · have hi : i' ≠ i := fun h ↦ hj.1 (by rw [h])
    simp [hi]
  · simp [mt (congrArg TuringNode.hd) hj.2.1]
  · simp [mt (congrArg TuringNode.tp) hj.2.2]

/-- Exact evaluation of `.fire i c true` for any configuration `x`. -/
@[simp, grind =]
theorem turingNetwork_eval_fire_true {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (x : TuringNode n T → Bool) (i : Fin n) (c : Fin (T + 1)) :
    (turingNetwork M T).eval x (.fire i c true) =
      (x (.st (.work i)) && x (.hd c) && x (.tp c)) := by
  rw [ThresholdNetwork.eval_eq_heaviside_sum, turingNetwork_weight, turingNetwork_threshold,
    sum_three_fire_support M x i c true, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [turingWeight_fire_true_st_work, turingWeight_fire_true_hd, turingWeight_fire_true_tp,
    turingThreshold_fire_true, ite_true, ← add_assoc]
  cases x (.st (.work i)) <;> cases x (.hd c) <;> cases x (.tp c) <;> simp <;> norm_num

/-- Exact evaluation of `.fire i c false` for any configuration `x`. -/
@[simp, grind =]
theorem turingNetwork_eval_fire_false {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (x : TuringNode n T → Bool) (i : Fin n) (c : Fin (T + 1)) :
    (turingNetwork M T).eval x (.fire i c false) =
      (x (.st (.work i)) && x (.hd c) && !x (.tp c)) := by
  rw [ThresholdNetwork.eval_eq_heaviside_sum, turingNetwork_weight, turingNetwork_threshold,
    sum_three_fire_support M x i c false, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [turingWeight_fire_false_st_work, turingWeight_fire_false_hd,
    turingWeight_fire_false_tp, turingThreshold_fire_false, ite_true, ← add_assoc]
  cases x (.st (.work i)) <;> cases x (.hd c) <;> cases x (.tp c) <;> simp <;> norm_num

/-- Exact evaluation of `.haltLatch` for any configuration `x`. -/
@[simp, grind =]
theorem turingNetwork_eval_haltLatch {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (x : TuringNode n T → Bool) :
    (turingNetwork M T).eval x .haltLatch = x (.st .halt) := by
  rw [ThresholdNetwork.eval_eq_heaviside_sum, turingNetwork_weight, turingNetwork_threshold]
  have hsub : (∑ j : TuringNode n T, if x j then turingWeight M T .haltLatch j else 0) =
      ∑ j ∈ ({.st .halt} : Finset (TuringNode n T)),
        if x j then turingWeight M T .haltLatch j else 0 := by
    refine sum_eq_sum_of_support _ x fun j hj ↦ ?_
    rw [Finset.mem_singleton] at hj
    rcases j with ⟨_ | _⟩ | _ | _ | ⟨_, _, _⟩ | _ | _ | _ <;> dsimp only [turingWeight]
    exact absurd rfl hj
  rw [hsub, Finset.sum_singleton, turingWeight_haltLatch_st_halt, turingThreshold_haltLatch]
  cases x (.st .halt) <;> simp

/-- Exact evaluation of `.hhd c` for any configuration `x`. -/
@[simp, grind =]
theorem turingNetwork_eval_hhd {n : ℕ} (M : FinitaryTM n) (T : ℕ) (x : TuringNode n T → Bool)
    (c : Fin (T + 1)) :
    (turingNetwork M T).eval x (.hhd c) = (x (.st .halt) && x (.hd c)) := by
  rw [ThresholdNetwork.eval_eq_heaviside_sum, turingNetwork_weight, turingNetwork_threshold]
  have hsub : (∑ j : TuringNode n T, if x j then turingWeight M T (.hhd c) j else 0) =
      ∑ j ∈ ({.st .halt, .hd c} : Finset (TuringNode n T)),
        if x j then turingWeight M T (.hhd c) j else 0 := by
    refine sum_eq_sum_of_support _ x fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases j with ⟨_ | _⟩ | c' | _ | ⟨_, _, _⟩ | _ | _ | _ <;> dsimp only [turingWeight]
    · exact absurd rfl hj.1
    · simp [mt (congrArg TuringNode.hd) hj.2]
  rw [hsub, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [turingWeight_hhd_st_halt, turingWeight_hhd_hd, turingThreshold_hhd, ite_true]
  cases x (.st .halt) <;> cases x (.hd c) <;> simp; norm_num

/-- Exact evaluation of `.pres c` for any configuration `x`. -/
@[simp, grind =]
theorem turingNetwork_eval_pres {n : ℕ} (M : FinitaryTM n) (T : ℕ) (x : TuringNode n T → Bool)
    (c : Fin (T + 1)) :
    (turingNetwork M T).eval x (.pres c) = (x (.tp c) && (x (.st .halt) || !x (.hd c))) := by
  rw [ThresholdNetwork.eval_eq_heaviside_sum, turingNetwork_weight, turingNetwork_threshold]
  have hsub : (∑ j : TuringNode n T, if x j then turingWeight M T (.pres c) j else 0) =
      ∑ j ∈ ({.tp c, .st .halt, .hd c} : Finset (TuringNode n T)),
        if x j then turingWeight M T (.pres c) j else 0 := by
    refine sum_eq_sum_of_support _ x fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases j with ⟨_ | _⟩ | c' | c' | ⟨_, _, _⟩ | _ | _ | _ <;> dsimp only [turingWeight]
    · exact absurd rfl hj.2.1
    · simp [mt (congrArg TuringNode.hd) hj.2.2]
    · simp [mt (congrArg TuringNode.tp) hj.1]
  rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [turingWeight_pres_tp, turingWeight_pres_st_halt, turingWeight_pres_hd,
    turingThreshold_pres, ite_true, ← add_assoc]
  cases x (.tp c) <;> cases x (.st .halt) <;> cases x (.hd c) <;> simp; norm_num

/-- General evaluation equivalence for any configuration-layer node `u` in `(turingNetwork M T)`. -/
theorem turingNetwork_eval_config_eq_true_iff {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (x : TuringNode n T → Bool) {u : TuringNode n T} (hu : u.isConfigLayer = true) :
    (turingNetwork M T).eval x u = true ↔
      ∃ j : TuringNode n T, x j = true ∧ turingWeight M T u j = 1 := by
  have hthr : turingThreshold n T u = 1 := by
    cases u <;> simp at hu <;> rfl
  rw [ThresholdNetwork.eval_eq_heaviside_sum, turingNetwork_weight, turingNetwork_threshold, hthr]
  exact heaviside_sum_sub_one_eq_true_iff (turingWeight M T u)
    (configLayer_weight_zero_or_one M hu) x

/-- Bipartite rule-layer decoupling: rule-layer outputs depend only on configuration-layer
inputs. -/
theorem turingNetwork_eval_eq_of_eq_on_configLayer {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {x y : TuringNode n T → Bool} (hxy : ∀ u, u.isConfigLayer = true → x u = y u)
    {u : TuringNode n T} (hu : u.isConfigLayer = false) :
    (turingNetwork M T).eval x u = (turingNetwork M T).eval y u := by
  cases u with
  | fire i c b =>
    cases b <;>
      simp [hxy _ (TuringNode.isConfigLayer_st _), hxy _ (TuringNode.isConfigLayer_hd _),
        hxy _ (TuringNode.isConfigLayer_tp _)]
  | haltLatch => simp [hxy _ (TuringNode.isConfigLayer_st _)]
  | hhd c =>
    simp [hxy _ (TuringNode.isConfigLayer_st _), hxy _ (TuringNode.isConfigLayer_hd _)]
  | pres c =>
    simp [hxy _ (TuringNode.isConfigLayer_tp _), hxy _ (TuringNode.isConfigLayer_st _),
      hxy _ (TuringNode.isConfigLayer_hd _)]
  | st _ | hd _ | tp _ => simp at hu

private lemma ruleLayer_of_configLayer_weight_eq_one {n T : ℕ} (M : FinitaryTM n)
    {u j : TuringNode n T} (hu : u.isConfigLayer = true) (hw : turingWeight M T u j = 1) :
    j.isConfigLayer = false := by
  by_contra hnot
  have hjt : j.isConfigLayer = true := Bool.eq_true_of_not_eq_false hnot
  rw [turingWeight_eq_zero_of_same_layer M T (hu.trans hjt.symm)] at hw
  norm_num at hw

/-- Bipartite configuration-layer decoupling: configuration-layer outputs depend only on
rule-layer inputs. -/
theorem turingNetwork_eval_eq_of_eq_on_ruleLayer {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {x y : TuringNode n T → Bool} (hxy : ∀ u, u.isConfigLayer = false → x u = y u)
    {u : TuringNode n T} (hu : u.isConfigLayer = true) :
    (turingNetwork M T).eval x u = (turingNetwork M T).eval y u := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [turingNetwork_eval_config_eq_true_iff M T x hu,
    turingNetwork_eval_config_eq_true_iff M T y hu]
  constructor <;> rintro ⟨j, hj, hw⟩
  · have hjf := ruleLayer_of_configLayer_weight_eq_one M hu hw
    exact ⟨j, (hxy j hjf).symm.trans hj, hw⟩
  · have hjf := ruleLayer_of_configLayer_weight_eq_one M hu hw
    exact ⟨j, (hxy j hjf).trans hj, hw⟩

end LayerEval

/-! ### Canonical Configuration Encoding and Simulation Theorems -/

section Simulation

/-- Canonical Boolean network configuration `E(q, h, τ) : TuringNode n T → Bool` representing a
Turing machine configuration `c = (q, h, τ)`. -/
@[expose]
def turingEncode (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n)) :
    TuringNode n T → Bool
  | .st q => decide (q = c.state)
  | .hd ch => decide (ch.1 = c.head)
  | .tp ch => c.tape ch.1
  | .fire i ch b => decide (c.state = .work i ∧ ch.1 = c.head ∧ c.tape ch.1 = b)
  | .haltLatch => decide (c.state = .halt)
  | .hhd ch => decide (c.state = .halt ∧ ch.1 = c.head)
  | .pres ch => c.tape ch.1 && (decide (c.state = .halt) || decide (ch.1 ≠ c.head))

@[simp, grind =] lemma turingEncode_st (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n))
    (q : FinitaryTMState n) :
    turingEncode n T c (.st q) = decide (q = c.state) := rfl

@[simp, grind =] lemma turingEncode_hd (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n))
    (ch : Fin (T + 1)) :
    turingEncode n T c (.hd ch) = decide (ch.1 = c.head) := rfl

@[simp, grind =] lemma turingEncode_tp (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n))
    (ch : Fin (T + 1)) :
    turingEncode n T c (.tp ch) = c.tape ch.1 := rfl

@[simp, grind =] lemma turingEncode_fire (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n))
    (i : Fin n) (ch : Fin (T + 1)) (b : Bool) :
    turingEncode n T c (.fire i ch b) =
      decide (c.state = .work i ∧ ch.1 = c.head ∧ c.tape ch.1 = b) :=
  rfl

@[simp, grind =] lemma turingEncode_haltLatch (n T : ℕ)
    (c : OneTapeTMConfig (FinitaryTMState n)) :
    turingEncode n T c .haltLatch = decide (c.state = .halt) := rfl

@[simp, grind =] lemma turingEncode_hhd (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n))
    (ch : Fin (T + 1)) :
    turingEncode n T c (.hhd ch) = decide (c.state = .halt ∧ ch.1 = c.head) := rfl

@[simp, grind =] lemma turingEncode_pres (n T : ℕ) (c : OneTapeTMConfig (FinitaryTMState n))
    (ch : Fin (T + 1)) :
    turingEncode n T c (.pres ch) =
      (c.tape ch.1 && (decide (c.state = .halt) || decide (ch.1 ≠ c.head))) :=
  rfl

/-- Every rule-layer node is already settled to its updated value on `turingEncode n T c`. -/
theorem turingNetwork_eval_ruleLayer_turingEncode {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (c : OneTapeTMConfig (FinitaryTMState n)) {u : TuringNode n T}
    (hu : u.isConfigLayer = false) :
    (turingNetwork M T).eval (turingEncode n T c) u = turingEncode n T c u := by
  cases u with
  | fire i ch b =>
    cases b <;> cases hq : c.state with
    | halt => simp [hq]
    | work i0 =>
      by_cases hi : i0 = i
      · subst hi
        by_cases hch : ch.1 = c.head <;> cases ht : c.tape ch.1 <;> simp [hq, hch, ht]
      · simp [hq, hi, Ne.symm hi]
  | haltLatch => simp [eq_comm]
  | hhd ch =>
    by_cases hq : c.state = .halt <;> by_cases hch : ch.1 = c.head <;>
      simp [hq, hch, eq_comm]
  | pres ch =>
    by_cases hq : c.state = .halt <;> by_cases hch : ch.1 = c.head <;>
      cases ht : c.tape ch.1 <;> simp [hq, hch, ht, eq_comm]
  | st _ | hd _ | tp _ => simp at hu

private lemma st_weight_eq_one_cases {n T : ℕ} (M : FinitaryTM n) (q : FinitaryTMState n)
    {j : TuringNode n T} (hw : turingWeight M T (.st q) j = 1) :
    (j = .haltLatch ∧ q = .halt) ∨ ∃ i c b, j = .fire i c b ∧ (M.trans i b).1 = q := by
  cases j with
  | haltLatch =>
    dsimp only [turingWeight_st_haltLatch] at hw
    split_ifs at hw with hq
    · exact Or.inl ⟨rfl, hq⟩
    · norm_num at hw
  | fire i c b =>
    dsimp only [turingWeight_st_fire] at hw
    split_ifs at hw with htr
    · exact Or.inr ⟨i, c, b, rfl, htr⟩
    · norm_num at hw
  | st _ | hd _ | tp _ | hhd _ | pres _ =>
    dsimp only [turingWeight] at hw
    norm_num at hw

private lemma hd_weight_eq_one_cases {n T : ℕ} (M : FinitaryTM n) (ch : Fin (T + 1))
    {j : TuringNode n T} (hw : turingWeight M T (.hd ch) j = 1) :
    (j = .hhd ch) ∨ ∃ i c b, j = .fire i c b ∧ (M.trans i b).2.2.move c.1 = ch.1 := by
  cases j with
  | hhd c =>
    dsimp only [turingWeight_hd_hhd] at hw
    split_ifs at hw with hcc
    · exact Or.inl (congrArg TuringNode.hhd hcc)
    · norm_num at hw
  | fire i c b =>
    dsimp only [turingWeight_hd_fire] at hw
    split_ifs at hw with hmv
    · exact Or.inr ⟨i, c, b, rfl, hmv⟩
    · norm_num at hw
  | st _ | hd _ | tp _ | haltLatch | pres _ =>
    dsimp only [turingWeight] at hw
    norm_num at hw

private lemma tp_weight_eq_one_cases {n T : ℕ} (M : FinitaryTM n) (ch : Fin (T + 1))
    {j : TuringNode n T} (hw : turingWeight M T (.tp ch) j = 1) :
    (j = .pres ch) ∨ ∃ i b, j = .fire i ch b ∧ (M.trans i b).2.1 = true := by
  cases j with
  | pres c =>
    dsimp only [turingWeight_tp_pres] at hw
    split_ifs at hw with hcc
    · exact Or.inl (congrArg TuringNode.pres hcc)
    · norm_num at hw
  | fire i c b =>
    dsimp only [turingWeight_tp_fire] at hw
    split_ifs at hw with hpair
    · exact Or.inr ⟨i, b, hpair.1 ▸ rfl, hpair.2⟩
    · norm_num at hw
  | st _ | hd _ | tp _ | haltLatch | hhd _ =>
    dsimp only [turingWeight] at hw
    norm_num at hw

private lemma eval_configLayer_turingEncode_st {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) (q : FinitaryTMState n) :
    (turingNetwork M T).eval (turingEncode n T c) (.st q) = decide (q = (M.step c).state) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [turingNetwork_eval_config_eq_true_iff M T _ (TuringNode.isConfigLayer_st q)]
  simp only [decide_eq_true_eq]
  rcases hcfg : c with ⟨q₀, h, tp⟩
  subst hcfg
  cases q₀ with
  | halt =>
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases st_weight_eq_one_cases M q hw with ⟨rfl, rfl⟩ | ⟨i, c', b, rfl, -⟩
      · rfl
      · simp at hj
    · intro hq
      subst hq
      exact ⟨.haltLatch, by simp, by simp⟩
  | work i₀ =>
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases st_weight_eq_one_cases M q hw with ⟨rfl, -⟩ | ⟨i, c', b, rfl, htr⟩
      · simp at hj
      · simp only [turingEncode_fire, decide_eq_true_eq, FinitaryTMState.work.injEq] at hj
        rcases hj with ⟨rfl, hch, rfl⟩
        rw [hch] at htr
        simp [htr]
    · intro hq
      refine ⟨.fire i₀ ⟨h, hh⟩ (tp h), by simp, ?_⟩
      simp [FinitaryTM.step_work] at hq
      simp [hq]

private lemma eval_configLayer_turingEncode_hd {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) (ch : Fin (T + 1)) :
    (turingNetwork M T).eval (turingEncode n T c) (.hd ch) = decide (ch.1 = (M.step c).head) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [turingNetwork_eval_config_eq_true_iff M T _ (TuringNode.isConfigLayer_hd ch)]
  simp only [decide_eq_true_eq]
  rcases hcfg : c with ⟨q₀, h, tp⟩
  subst hcfg
  cases q₀ with
  | halt =>
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases hd_weight_eq_one_cases M ch hw with rfl | ⟨i, c', b, rfl, -⟩
      · simpa using hj
      · simp at hj
    · intro hch
      change ch.1 = h at hch
      exact ⟨.hhd ch, by simp [hch], by simp⟩
  | work i₀ =>
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases hd_weight_eq_one_cases M ch hw with rfl | ⟨i, c', b, rfl, hmv⟩
      · simp at hj
      · simp only [turingEncode_fire, decide_eq_true_eq, FinitaryTMState.work.injEq] at hj
        rcases hj with ⟨rfl, rfl, rfl⟩
        simp [FinitaryTM.step_work, hmv]
    · intro hch
      refine ⟨.fire i₀ ⟨h, hh⟩ (tp h), by simp, ?_⟩
      simp [FinitaryTM.step_work] at hch
      simp [hch]

private lemma eval_configLayer_turingEncode_tp {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (c : OneTapeTMConfig (FinitaryTMState n)) (ch : Fin (T + 1)) :
    (turingNetwork M T).eval (turingEncode n T c) (.tp ch) = (M.step c).tape ch.1 := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [turingNetwork_eval_config_eq_true_iff M T _ (TuringNode.isConfigLayer_tp ch)]
  rcases hcfg : c with ⟨q₀, h, tp⟩
  subst hcfg
  cases q₀ with
  | halt =>
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases tp_weight_eq_one_cases M ch hw with rfl | ⟨i, b, rfl, -⟩
      · simpa [FinitaryTM.step_halt] using hj
      · simp at hj
    · intro htp
      refine ⟨.pres ch, ?_, by simp⟩
      simpa [FinitaryTM.step_halt] using htp
  | work i₀ =>
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases tp_weight_eq_one_cases M ch hw with rfl | ⟨i, b, rfl, hwr⟩
      · simp only [turingEncode_pres, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
        rcases hj with ⟨htp, hhalt | hne⟩
        · nomatch hhalt
        · simp [FinitaryTM.step_work, Function.update_of_ne hne, htp]
      · simp only [turingEncode_fire, decide_eq_true_eq, FinitaryTMState.work.injEq] at hj
        rcases hj with ⟨rfl, hch, rfl⟩
        rw [hch] at hwr
        simp [FinitaryTM.step_work, hch, hwr]
    · intro htp
      by_cases hch : ch.1 = h
      · refine ⟨.fire i₀ ch (tp ch.1), ?_, ?_⟩
        · simp [hch]
        · simp only [FinitaryTM.step_work, hch, Function.update_self] at htp
          simp [turingWeight_tp_fire, hch, htp]
      · refine ⟨.pres ch, ?_, by simp⟩
        simp only [FinitaryTM.step_work, Function.update_of_ne hch] at htp
        simp [htp, hch]

/-- On the configuration layer, `(turingNetwork M T).eval (turingEncode n T c)` computes
`turingEncode n T (M.step c)` whenever `c.head < T + 1`. -/
theorem turingNetwork_eval_configLayer_turingEncode {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) {u : TuringNode n T}
    (hu : u.isConfigLayer = true) :
    (turingNetwork M T).eval (turingEncode n T c) u = turingEncode n T (M.step c) u := by
  cases u with
  | st q => exact eval_configLayer_turingEncode_st M T hh q
  | hd ch => exact eval_configLayer_turingEncode_hd M T hh ch
  | tp ch => exact eval_configLayer_turingEncode_tp M T c ch
  | fire _ _ _ | haltLatch | hhd _ | pres _ => simp at hu

/-- Once `c.state = .halt`, the canonical encoding `turingEncode n T c` is a fixed point of
`(turingNetwork M T).eval`. -/
theorem isFixedPt_turingNetwork_eval_turingEncode_of_halt {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hhalt : c.state = .halt) :
    Function.IsFixedPt (turingNetwork M T).eval (turingEncode n T c) := by
  funext u
  cases u with
  | fire _ _ _ | haltLatch | hhd _ | pres _ =>
    exact turingNetwork_eval_ruleLayer_turingEncode M T c (by simp)
  | st q =>
    refine Bool.eq_iff_iff.mpr ?_
    rw [turingNetwork_eval_config_eq_true_iff M T _ (TuringNode.isConfigLayer_st q)]
    simp only [turingEncode_st, decide_eq_true_eq, hhalt]
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases st_weight_eq_one_cases M q hw with ⟨rfl, rfl⟩ | ⟨i, c', b, rfl, -⟩
      · rfl
      · simp [hhalt] at hj
    · intro hq
      subst hq
      exact ⟨.haltLatch, by simp [hhalt], by simp⟩
  | hd ch =>
    refine Bool.eq_iff_iff.mpr ?_
    rw [turingNetwork_eval_config_eq_true_iff M T _ (TuringNode.isConfigLayer_hd ch)]
    simp only [turingEncode_hd, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hw⟩
      rcases hd_weight_eq_one_cases M ch hw with rfl | ⟨i, c', b, rfl, -⟩
      · simpa [hhalt] using hj
      · simp [hhalt] at hj
    · intro hch
      exact ⟨.hhd ch, by simp [hhalt, hch], by simp⟩
  | tp ch =>
    exact (eval_configLayer_turingEncode_tp M T c ch).trans (by simp [hhalt])

private lemma eval_turingEncode_eq_mid {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) :
    (turingNetwork M T).eval (turingEncode n T c) =
      fun u ↦ if u.isConfigLayer then turingEncode n T (M.step c) u else turingEncode n T c u := by
  funext u
  cases hu : u.isConfigLayer
  · simp [turingNetwork_eval_ruleLayer_turingEncode M T c hu]
  · simp [turingNetwork_eval_configLayer_turingEncode M T hh hu]

private lemma updateBlock_configLayer_turingEncode_eq_mid {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) :
    updateBlock (turingNetwork M T).eval (turingConfigLayer n T) (turingEncode n T c) =
      fun u ↦ if u.isConfigLayer then turingEncode n T (M.step c) u else turingEncode n T c u := by
  funext u
  by_cases hu : u.isConfigLayer = true
  · rw [updateBlock_of_mem ((mem_turingConfigLayer_iff u).mpr hu)]
    simp [hu, turingNetwork_eval_configLayer_turingEncode M T hh hu]
  · have huf : u.isConfigLayer = false := Bool.eq_false_iff.mpr hu
    rw [updateBlock_of_notMem (by simp [huf])]
    simp [huf]

/-- Single-step parallel simulation: two parallel updates of `turingNetwork M T` on
`turingEncode n T c` compute `turingEncode n T (M.step c)` whenever `c.head < T + 1`. -/
theorem turingNetwork_iterate_two_turingEncode {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) :
    (((turingNetwork M T).eval)^[2]) (turingEncode n T c) = turingEncode n T (M.step c) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, eval_turingEncode_eq_mid M T hh]
  let mid : TuringNode n T → Bool :=
    fun u ↦ if u.isConfigLayer then turingEncode n T (M.step c) u else turingEncode n T c u
  funext u
  cases hu : u.isConfigLayer
  · have hcov := turingNetwork_eval_eq_of_eq_on_configLayer M T (x := mid)
      (y := turingEncode n T (M.step c)) (fun v hv ↦ by simp [mid, hv]) hu
    exact hcov.trans (turingNetwork_eval_ruleLayer_turingEncode M T (M.step c) hu)
  · have hcor := turingNetwork_eval_eq_of_eq_on_ruleLayer M T (x := mid)
      (y := turingEncode n T c) (fun v hv ↦ by simp [mid, hv]) hu
    exact hcor.trans (turingNetwork_eval_configLayer_turingEncode M T hh hu)

/-- Single-step parallel-schedule simulation via `parallelSchedule (TuringNode n T)`. -/
theorem globalTransition_parallelSchedule_iterate_two_turingEncode {n : ℕ} (M : FinitaryTM n)
    (T : ℕ) {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) :
    (((parallelSchedule (TuringNode n T)).globalTransition (turingNetwork M T).eval)^[2])
        (turingEncode n T c) =
      turingEncode n T (M.step c) := by
  rw [globalTransition_parallelSchedule]
  exact turingNetwork_iterate_two_turingEncode M T hh

/-- Single-step block-sequential simulation: one period of `turingSchedule n T` on
`turingEncode n T c` computes `turingEncode n T (M.step c)` whenever `c.head < T + 1`. -/
theorem globalTransition_turingSchedule_turingEncode {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    {c : OneTapeTMConfig (FinitaryTMState n)} (hh : c.head < T + 1) :
    (turingSchedule n T).globalTransition (turingNetwork M T).eval (turingEncode n T c) =
      turingEncode n T (M.step c) := by
  rw [(turingSchedule n T).globalTransition_apply, turingSchedule_blocks]
  rw [List.foldl_cons, List.foldl_cons, List.foldl_nil,
    updateBlock_configLayer_turingEncode_eq_mid M T hh]
  let mid : TuringNode n T → Bool :=
    fun u ↦ if u.isConfigLayer then turingEncode n T (M.step c) u else turingEncode n T c u
  funext u
  by_cases hu : u.isConfigLayer = false
  · rw [updateBlock_of_mem ((mem_turingRuleLayer_iff u).mpr hu)]
    have hcov := turingNetwork_eval_eq_of_eq_on_configLayer M T (x := mid)
      (y := turingEncode n T (M.step c)) (fun v hv ↦ by simp [mid, hv]) hu
    exact hcov.trans (turingNetwork_eval_ruleLayer_turingEncode M T (M.step c) hu)
  · have hut : u.isConfigLayer = true := Bool.eq_true_of_not_eq_false hu
    rw [updateBlock_of_notMem (by simp [hut])]
    simp [hut]

/-- Multi-step parallel simulation: after `2 * k` steps (`k ≤ T`), `(turingNetwork M T).eval`
reaches `turingEncode n T (M.evalSteps k input)`. -/
theorem turingNetwork_iterate_two_mul_evalSteps {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (input : ℕ → Bool) {k : ℕ} (hk : k ≤ T) :
    (((turingNetwork M T).eval)^[2 * k]) (turingEncode n T (M.initConfig input)) =
      turingEncode n T (M.evalSteps k input) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hhead : (M.evalSteps k input).head < T + 1 :=
      lt_of_le_of_lt (M.evalSteps_head_le k input) (by omega)
    rw [Nat.mul_add, Nat.mul_one, add_comm, Function.iterate_add_apply,
      ih (Nat.le_of_lt hk), turingNetwork_iterate_two_turingEncode M T hhead,
      FinitaryTM.evalSteps_succ]

/-- Multi-step parallel-schedule simulation via `parallelSchedule (TuringNode n T)`. -/
theorem iterate_parallelSchedule_turingNetwork_two_mul_evalSteps {n : ℕ} (M : FinitaryTM n)
    (T : ℕ) (input : ℕ → Bool) {k : ℕ} (hk : k ≤ T) :
    (((parallelSchedule (TuringNode n T)).globalTransition (turingNetwork M T).eval)^[2 * k])
        (turingEncode n T (M.initConfig input)) =
      turingEncode n T (M.evalSteps k input) := by
  rw [globalTransition_parallelSchedule]
  exact turingNetwork_iterate_two_mul_evalSteps M T input hk

/-- Multi-step block-sequential simulation: after `k` periods (`k ≤ T`), `turingSchedule n T`
reaches `turingEncode n T (M.evalSteps k input)`. -/
theorem iterate_turingSchedule_evalSteps {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (input : ℕ → Bool) {k : ℕ} (hk : k ≤ T) :
    (((turingSchedule n T).globalTransition (turingNetwork M T).eval)^[k])
        (turingEncode n T (M.initConfig input)) =
      turingEncode n T (M.evalSteps k input) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hhead : (M.evalSteps k input).head < T + 1 :=
      lt_of_le_of_lt (M.evalSteps_head_le k input) (by omega)
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hk),
      globalTransition_turingSchedule_turingEncode M T hhead, FinitaryTM.evalSteps_succ]

/-- Halting readout equivalence under parallel updating (`k ≤ T`). -/
theorem haltsInSteps_iff_turingNetwork_parallel {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (input : ℕ → Bool) {k : ℕ} (hk : k ≤ T) :
    M.HaltsInSteps input k ↔
      (((turingNetwork M T).eval)^[2 * k]) (turingEncode n T (M.initConfig input)) (.st .halt) =
        true := by
  rw [turingNetwork_iterate_two_mul_evalSteps M T input hk, FinitaryTM.haltsInSteps_iff,
    turingEncode_st, decide_eq_true_eq, eq_comm]

/-- Halting readout equivalence under block-sequential updating `turingSchedule n T` (`k ≤ T`). -/
theorem haltsInSteps_iff_turingNetwork_turingSchedule {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (input : ℕ → Bool) {k : ℕ} (hk : k ≤ T) :
    M.HaltsInSteps input k ↔
      (((turingSchedule n T).globalTransition (turingNetwork M T).eval)^[k])
          (turingEncode n T (M.initConfig input)) (.st .halt) =
        true := by
  rw [iterate_turingSchedule_evalSteps M T input hk, FinitaryTM.haltsInSteps_iff,
    turingEncode_st, decide_eq_true_eq, eq_comm]

/-- Once `M` halts at step `k ≤ T`, the simulated configuration becomes a fixed point of
`(turingNetwork M T).eval` and hence also of `(turingSchedule n T).globalTransition _`. -/
theorem isFixedPt_turingNetwork_of_haltsInSteps {n : ℕ} (M : FinitaryTM n) (T : ℕ)
    (input : ℕ → Bool) {k : ℕ} (hk : k ≤ T) (hhalt : M.HaltsInSteps input k) :
    Function.IsFixedPt (turingNetwork M T).eval
        ((((turingNetwork M T).eval)^[2 * k]) (turingEncode n T (M.initConfig input))) ∧
      Function.IsFixedPt ((turingSchedule n T).globalTransition (turingNetwork M T).eval)
        ((((turingSchedule n T).globalTransition (turingNetwork M T).eval)^[k])
          (turingEncode n T (M.initConfig input))) := by
  rw [turingNetwork_iterate_two_mul_evalSteps M T input hk,
    iterate_turingSchedule_evalSteps M T input hk]
  have hfix : Function.IsFixedPt (turingNetwork M T).eval
      (turingEncode n T (M.evalSteps k input)) :=
    isFixedPt_turingNetwork_eval_turingEncode_of_halt M T hhalt
  exact ⟨hfix, isFixedPt_globalTransition_of_isFixedPt (turingSchedule n T) hfix⟩

/-- Explicit `1`-work-state halting witness realized by `turingNetwork finitaryHaltTM T` for any
horizon `T` and input tape `input`: node `.st .halt` is active immediately at step `0`, and the
initial encoded configuration is already fixed. -/
theorem turingNetwork_finitaryHaltTM (T : ℕ) (input : ℕ → Bool) :
    let M := finitaryHaltTM 1
    let N := turingNetwork M T
    let x₀ := turingEncode 1 T (M.initConfig input)
    x₀ (.st .halt) = true ∧ Function.IsFixedPt N.eval x₀ ∧
      M.HaltsInSteps input 0 := by
  refine ⟨?_, ?_, finitaryHaltTM_haltsInSteps_zero 1 input⟩
  · rw [turingEncode_st, ← FinitaryTM.evalSteps_zero, finitaryHaltTM_evalSteps]
    rfl
  · exact isFixedPt_turingNetwork_eval_turingEncode_of_halt (finitaryHaltTM 1) T rfl

/-- Explicit `1`-work-state non-halting witness realized by `turingNetwork finitaryLoopTM T` over
any horizon `T`: node `.st .halt` remains `false` after `2 * T` parallel steps and after `T`
block-sequential steps. -/
theorem turingNetwork_finitaryLoopTM (T : ℕ) (input : ℕ → Bool) :
    let M := finitaryLoopTM
    let N := turingNetwork M T
    let x₀ := turingEncode 1 T (M.initConfig input)
    ((N.eval^[2 * T]) x₀) (.st .halt) = false ∧
      ((((turingSchedule 1 T).globalTransition N.eval)^[T]) x₀) (.st .halt) = false ∧
      ¬ M.Halts input := by
  refine ⟨?_, ?_, not_halts_finitaryLoopTM input⟩
  · rw [turingNetwork_iterate_two_mul_evalSteps finitaryLoopTM T input le_rfl,
      turingEncode_st, finitaryLoopTM_evalSteps_state]
    decide
  · rw [iterate_turingSchedule_evalSteps finitaryLoopTM T input le_rfl,
      turingEncode_st, finitaryLoopTM_evalSteps_state]
    decide

end Simulation

end PaperLib.Dynamics
