module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Computability.Automata.RabinAutomaton
public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.Computability.Complexity.BinaryArith.Basic

import Mathlib.Data.Rat.Cast.Order

/-!
# Rational Finite MDPs, Finite-Indexed Automata, and Binary Encodings

This module defines finite-state, finite-action Markov decision processes with rational transition
probabilities (`ProbabilityTheory.RatFiniteMDP`), finite-indexed deterministic Rabin automata
(`ProbabilityTheory.FinDRA`), canonical self-delimiting injective binary encodings into `List Bool`
built on `Computability.encodeFramedBoolLists`, `Computability.encodeBinaryNat`, and
`Computability.encodeBinaryInt`, and bundled decision-problem instance types in `Type` suitable for
polynomial-time and space complexity classes (reusing `_root_.FinDFA` for finite-indexed DFAs).

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.RatFiniteMDP`, `ProbabilityTheory.RatFiniteMDP.toFiniteMDP`:
  rational-transition finite MDP carrier and its coercion to `ProbabilityTheory.EnabledFiniteMDP`.
- `ProbabilityTheory.FinDRA`, `ProbabilityTheory.FinDRA.toDRA`: finite-indexed deterministic
  Rabin automaton carrier and its coercion to `Computability.DRA`.
- `ProbabilityTheory.encodeFinsetBitVec`: characteristic bit-vector encoding of `Finset (Fin n)`.
- `ProbabilityTheory.encodeRatFiniteMDP`, `ProbabilityTheory.encodeFinDRA`,
  `ProbabilityTheory.encodeFinDFA`: injective binary encodings for MDPs, `FinDRA`, and `FinDFA`.
- `ProbabilityTheory.RatMDPEffectInstance`, `ProbabilityTheory.RatMDPCauseEffectInstance`,
  `ProbabilityTheory.RatMDPThresholdInstance`, `ProbabilityTheory.RatMDPDRAInstance`,
  `ProbabilityTheory.RatMDPDRACauseInstance`, `ProbabilityTheory.RatMDPDRADFAInstance`,
  `ProbabilityTheory.RatMDPDRAThresholdInstance` and their injective binary encodings.
- `ProbabilityTheory.exampleRatFiniteMDP`: explicit non-degenerate 3-state, 2-action rational MDP
  witness with non-Markov-chain branching, terminal and non-terminal states, full reachability,
  positive encoding length, and distinct-encoding witness.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Rational finite MDPs -/

/-- A finite-state, finite-action Markov decision process with rational transition probabilities
indexed by `Fin numStates` and `Fin numActions`. -/
structure RatFiniteMDP : Type where
  /-- Number of states in the MDP. -/
  numStates : ℕ
  /-- Number of actions in the MDP. -/
  numActions : ℕ
  /-- Designated initial state. -/
  init : Fin numStates
  /-- Rational transition probability `trans s a t` from state `s` to state `t` under action `a`. -/
  trans : Fin numStates → Fin numActions → Fin numStates → ℚ
  /-- All transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s a t, 0 ≤ trans s a t
  /-- Every state-action pair is either disabled (row sum `0`) or enabled (row sum `1`). -/
  trans_sum_zero_or_one :
    ∀ s a, ∑ t : Fin numStates, trans s a t = 0 ∨ ∑ t : Fin numStates, trans s a t = 1

namespace RatFiniteMDP

/-- Every rational finite MDP has at least one state (witnessed by `init`). -/
theorem numStates_pos (R : RatFiniteMDP) : 0 < R.numStates :=
  Fin.pos R.init

/-- Coerce a rational finite MDP to a real-valued `EnabledFiniteMDP` on `Fin R.numStates` and
`Fin R.numActions`. -/
noncomputable def toFiniteMDP (R : RatFiniteMDP) :
    EnabledFiniteMDP (Fin R.numStates) (Fin R.numActions) where
  init := R.init
  trans s a t := (R.trans s a t : ℝ)
  trans_nonneg s a t := Rat.cast_nonneg.mpr (R.trans_nonneg s a t)
  trans_sum_zero_or_one s a := by
    rcases R.trans_sum_zero_or_one s a with h0 | h1
    · left
      rw [← Rat.cast_sum, h0, Rat.cast_zero]
    · right
      rw [← Rat.cast_sum, h1, Rat.cast_one]

/-- Definitional characterization of `RatFiniteMDP.toFiniteMDP`. -/
theorem toFiniteMDP_def (R : RatFiniteMDP) :
    R.toFiniteMDP =
      { init := R.init
        trans := fun s a t ↦ (R.trans s a t : ℝ)
        trans_nonneg := fun s a t ↦ Rat.cast_nonneg.mpr (R.trans_nonneg s a t)
        trans_sum_zero_or_one := fun s a ↦ by
          rcases R.trans_sum_zero_or_one s a with h0 | h1
          · left; rw [← Rat.cast_sum, h0, Rat.cast_zero]
          · right; rw [← Rat.cast_sum, h1, Rat.cast_one] } := by
  rfl

/-- The initial state of `R.toFiniteMDP` is `R.init`. -/
@[simp]
theorem toFiniteMDP_init (R : RatFiniteMDP) : R.toFiniteMDP.init = R.init := by rfl

/-- Transition probabilities of `R.toFiniteMDP` are the real casts of `R.trans`. -/
@[simp]
theorem toFiniteMDP_trans (R : RatFiniteMDP) (s : Fin R.numStates) (a : Fin R.numActions)
    (t : Fin R.numStates) :
    R.toFiniteMDP.trans s a t = (R.trans s a t : ℝ) := by rfl

/-- An action `a` is enabled at state `s` in `R.toFiniteMDP` iff its rational transition row
sums to `1`. -/
theorem toFiniteMDP_mem_enabled_iff (R : RatFiniteMDP) {s : Fin R.numStates}
    {a : Fin R.numActions} :
    a ∈ R.toFiniteMDP.enabled s ↔ ∑ t : Fin R.numStates, R.trans s a t = 1 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  simp only [toFiniteMDP_trans, ← Rat.cast_sum]
  exact_mod_cast Iff.rfl

/-- An action `a` is disabled at state `s` in `R.toFiniteMDP` iff its rational transition row
sums to `0`. -/
theorem toFiniteMDP_notMem_enabled_iff_sum_zero (R : RatFiniteMDP) {s : Fin R.numStates}
    {a : Fin R.numActions} :
    a ∉ R.toFiniteMDP.enabled s ↔ ∑ t : Fin R.numStates, R.trans s a t = 0 := by
  rw [EnabledFiniteMDP.notMem_enabled_iff_sum_zero]
  simp only [toFiniteMDP_trans, ← Rat.cast_sum]
  exact_mod_cast Iff.rfl

/-- A state `s` is terminal in `R.toFiniteMDP` iff every action has rational transition row sum
equal to `0`. -/
theorem toFiniteMDP_isTerminal_iff (R : RatFiniteMDP) {s : Fin R.numStates} :
    R.toFiniteMDP.IsMDPTerminal s ↔
      ∀ a : Fin R.numActions, ∑ t : Fin R.numStates, R.trans s a t = 0 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun a ↦ R.toFiniteMDP_notMem_enabled_iff_sum_zero

end RatFiniteMDP

/-! ### Finite-indexed deterministic Rabin automata -/

/-- A finite-state deterministic Rabin automaton over input alphabet `Fin n` with state space
`Fin numStates` and finite list of Rabin acceptance pairs `(L, K)`. -/
structure FinDRA (n : ℕ) : Type where
  /-- Number of automaton states. -/
  numStates : ℕ
  /-- Initial state of the automaton. -/
  init : Fin numStates
  /-- Deterministic transition function. -/
  step : Fin numStates → Fin n → Fin numStates
  /-- Finite list of Rabin acceptance pairs `(L, K)`. -/
  acc : List (Finset (Fin numStates) × Finset (Fin numStates))

namespace FinDRA

/-- Every finite-indexed DRA has at least one state (witnessed by `init`). -/
theorem numStates_pos {n : ℕ} (A : FinDRA n) : 0 < A.numStates :=
  Fin.pos A.init

/-- Coerce a finite-indexed DRA to a `Computability.DRA` on `Fin n` and `Fin A.numStates`. -/
def toDRA {n : ℕ} (A : FinDRA n) : Computability.DRA (Fin n) (Fin A.numStates) where
  init := A.init
  step := A.step
  acc :=
    { p | ∃ pair ∈ A.acc,
      p.1 = (pair.1 : Set (Fin A.numStates)) ∧ p.2 = (pair.2 : Set (Fin A.numStates)) }

/-- Definitional characterization of `FinDRA.toDRA`. -/
theorem toDRA_def {n : ℕ} (A : FinDRA n) :
    A.toDRA =
      { init := A.init
        step := A.step
        acc :=
          { p | ∃ pair ∈ A.acc,
            p.1 = (pair.1 : Set (Fin A.numStates)) ∧
              p.2 = (pair.2 : Set (Fin A.numStates)) } } := by
  rfl

/-- The initial state of `A.toDRA` is `A.init`. -/
@[simp]
theorem toDRA_init {n : ℕ} (A : FinDRA n) : A.toDRA.init = A.init := by rfl

/-- The transition function of `A.toDRA` is `A.step`. -/
@[simp]
theorem toDRA_step {n : ℕ} (A : FinDRA n) : A.toDRA.step = A.step := by rfl

/-- The acceptance set of `A.toDRA` consists of the coerced pairs from `A.acc`. -/
@[simp]
theorem toDRA_acc {n : ℕ} (A : FinDRA n) :
    A.toDRA.acc =
      { p | ∃ pair ∈ A.acc,
        p.1 = (pair.1 : Set (Fin A.numStates)) ∧ p.2 = (pair.2 : Set (Fin A.numStates)) } := by
  rfl

end FinDRA

/-! ### Characteristic bit-vector encoding of finite subsets -/

/-- Characteristic bit-vector encoding of a finite subset of `Fin n`. -/
def encodeFinsetBitVec {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i : Fin n ↦ decide (i ∈ S))

/-- Definitional characterization of `encodeFinsetBitVec`. -/
theorem encodeFinsetBitVec_def {n : ℕ} (S : Finset (Fin n)) :
    encodeFinsetBitVec S = List.ofFn (fun i : Fin n ↦ decide (i ∈ S)) := by rfl

/-- The bit-vector encoding of a subset of `Fin n` has length `n`. -/
@[simp]
theorem length_encodeFinsetBitVec {n : ℕ} (S : Finset (Fin n)) :
    (encodeFinsetBitVec S).length = n := by
  simp [encodeFinsetBitVec_def]

/-- `encodeFinsetBitVec` is injective on `Finset (Fin n)`. -/
theorem encodeFinsetBitVec_injective (n : ℕ) :
    Function.Injective (@encodeFinsetBitVec n) := by
  intro S₁ S₂ h
  simp only [encodeFinsetBitVec_def] at h
  have hfn := List.ofFn_injective h
  ext i
  have hi := congrFun hfn i
  have hiff := congrArg (fun b ↦ b = true) hi
  simpa [decide_eq_true_iff] using hiff

/-! ### Canonical binary encodings of rational MDPs and finite-indexed automata -/

private theorem encodeRatPair_injective :
    Function.Injective (fun q : ℚ ↦
      Computability.encodeFramedBoolLists
        [Computability.encodeBinaryInt q.num, Computability.encodeBinaryNat q.den]) := by
  intro q₁ q₂ h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  exact Rat.ext (Computability.encodeBinaryInt_injective heq.1)
    (Computability.encodeBinaryNat_injective heq.2)

/-- Canonical self-delimiting binary encoding of a rational finite MDP using
`Computability.encodeFramedBoolLists`, `Computability.encodeBinaryNat`, and
`Computability.encodeBinaryInt`. -/
def encodeRatFiniteMDP (R : RatFiniteMDP) : List Bool :=
  Computability.encodeFramedBoolLists
    [ Computability.encodeBinaryNat R.numStates
    , Computability.encodeBinaryNat R.numActions
    , Computability.encodeBinaryNat R.init.val
    , Computability.encodeFramedBoolLists
        (List.ofFn fun s : Fin R.numStates ↦
          Computability.encodeFramedBoolLists
            (List.ofFn fun a : Fin R.numActions ↦
              Computability.encodeFramedBoolLists
                (List.ofFn fun t : Fin R.numStates ↦
                  Computability.encodeFramedBoolLists
                    [ Computability.encodeBinaryInt (R.trans s a t).num
                    , Computability.encodeBinaryNat (R.trans s a t).den ]))) ]

/-- Definitional characterization of `encodeRatFiniteMDP`. -/
theorem encodeRatFiniteMDP_def (R : RatFiniteMDP) :
    encodeRatFiniteMDP R =
      Computability.encodeFramedBoolLists
        [ Computability.encodeBinaryNat R.numStates
        , Computability.encodeBinaryNat R.numActions
        , Computability.encodeBinaryNat R.init.val
        , Computability.encodeFramedBoolLists
            (List.ofFn fun s : Fin R.numStates ↦
              Computability.encodeFramedBoolLists
                (List.ofFn fun a : Fin R.numActions ↦
                  Computability.encodeFramedBoolLists
                    (List.ofFn fun t : Fin R.numStates ↦
                      Computability.encodeFramedBoolLists
                        [ Computability.encodeBinaryInt (R.trans s a t).num
                        , Computability.encodeBinaryNat (R.trans s a t).den ]))) ] := by rfl

/-- Every rational finite MDP has a strictly positive binary encoding length. -/
theorem length_encodeRatFiniteMDP_pos (R : RatFiniteMDP) :
    0 < (encodeRatFiniteMDP R).length := by
  rw [encodeRatFiniteMDP_def]
  have hle := Computability.length_le_length_encodeFramedBoolLists
    [ Computability.encodeBinaryNat R.numStates
    , Computability.encodeBinaryNat R.numActions
    , Computability.encodeBinaryNat R.init.val
    , Computability.encodeFramedBoolLists
        (List.ofFn fun s : Fin R.numStates ↦
          Computability.encodeFramedBoolLists
            (List.ofFn fun a : Fin R.numActions ↦
              Computability.encodeFramedBoolLists
                (List.ofFn fun t : Fin R.numStates ↦
                  Computability.encodeFramedBoolLists
                    [ Computability.encodeBinaryInt (R.trans s a t).num
                    , Computability.encodeBinaryNat (R.trans s a t).den ]))) ]
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-- `encodeRatFiniteMDP` is injective. -/
theorem encodeRatFiniteMDP_injective : Function.Injective encodeRatFiniteMDP := by
  rintro ⟨n₁, m₁, init₁, trans₁, _, _⟩ ⟨n₂, m₂, init₂, trans₂, _, _⟩ h
  simp only [encodeRatFiniteMDP_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hn, hm, hinit, htrans⟩
  obtain rfl := Computability.encodeBinaryNat_injective hn
  obtain rfl := Computability.encodeBinaryNat_injective hm
  obtain rfl := Fin.ext (Computability.encodeBinaryNat_injective hinit)
  have hs := List.ofFn_injective (Computability.encodeFramedBoolLists_injective htrans)
  have htr : trans₁ = trans₂ := by
    funext s a t
    have ha := List.ofFn_injective
      (Computability.encodeFramedBoolLists_injective (congrFun hs s))
    have ht := List.ofFn_injective
      (Computability.encodeFramedBoolLists_injective (congrFun ha a))
    exact encodeRatPair_injective (congrFun ht t)
  subst htr
  rfl

/-- Canonical self-delimiting binary encoding of a finite-indexed deterministic Rabin automaton
over alphabet `Fin n`. -/
def encodeFinDRA {n : ℕ} (A : FinDRA n) : List Bool :=
  Computability.encodeFramedBoolLists
    [ Computability.encodeBinaryNat A.numStates
    , Computability.encodeBinaryNat A.init.val
    , Computability.encodeFramedBoolLists
        (List.ofFn fun q : Fin A.numStates ↦
          Computability.encodeFramedBoolLists
            (List.ofFn fun a : Fin n ↦
              Computability.encodeBinaryNat (A.step q a).val))
    , Computability.encodeFramedBoolLists
        (A.acc.map fun p ↦
          Computability.encodeFramedBoolLists
            [encodeFinsetBitVec p.1, encodeFinsetBitVec p.2]) ]

/-- Definitional characterization of `encodeFinDRA`. -/
theorem encodeFinDRA_def {n : ℕ} (A : FinDRA n) :
    encodeFinDRA A =
      Computability.encodeFramedBoolLists
        [ Computability.encodeBinaryNat A.numStates
        , Computability.encodeBinaryNat A.init.val
        , Computability.encodeFramedBoolLists
            (List.ofFn fun q : Fin A.numStates ↦
              Computability.encodeFramedBoolLists
                (List.ofFn fun a : Fin n ↦
                  Computability.encodeBinaryNat (A.step q a).val))
        , Computability.encodeFramedBoolLists
            (A.acc.map fun p ↦
              Computability.encodeFramedBoolLists
                [encodeFinsetBitVec p.1, encodeFinsetBitVec p.2]) ] := by rfl

private theorem finsetPairEncode_injective (m : ℕ) :
    Function.Injective
      (fun p : Finset (Fin m) × Finset (Fin m) ↦
        Computability.encodeFramedBoolLists
          [encodeFinsetBitVec p.1, encodeFinsetBitVec p.2]) := by
  intro p₁ p₂ h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  exact Prod.ext (encodeFinsetBitVec_injective m heq.1)
    (encodeFinsetBitVec_injective m heq.2)

/-- `encodeFinDRA` is injective. -/
theorem encodeFinDRA_injective (n : ℕ) : Function.Injective (@encodeFinDRA n) := by
  rintro ⟨m₁, init₁, step₁, acc₁⟩ ⟨m₂, init₂, step₂, acc₂⟩ h
  simp only [encodeFinDRA_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, hinit, hstepEnc, haccEnc⟩
  obtain rfl := Computability.encodeBinaryNat_injective hm
  obtain rfl := Fin.ext (Computability.encodeBinaryNat_injective hinit)
  have hq := List.ofFn_injective (Computability.encodeFramedBoolLists_injective hstepEnc)
  have hstep : step₁ = step₂ := by
    funext q a
    have ha := List.ofFn_injective
      (Computability.encodeFramedBoolLists_injective (congrFun hq q))
    exact Fin.ext (Computability.encodeBinaryNat_injective (congrFun ha a))
  obtain rfl := hstep
  have hacc :=
    (List.map_injective_iff.mpr (finsetPairEncode_injective m₁))
      (Computability.encodeFramedBoolLists_injective haccEnc)
  obtain rfl := hacc
  rfl

/-- Canonical self-delimiting binary encoding of a finite-indexed deterministic finite automaton
`_root_.FinDFA (Fin n)` over alphabet `Fin n`. -/
def encodeFinDFA {n : ℕ} (A : FinDFA (Fin n)) : List Bool :=
  Computability.encodeFramedBoolLists
    [ Computability.encodeBinaryNat A.stateCount
    , Computability.encodeBinaryNat A.start.val
    , Computability.encodeFramedBoolLists
        (List.ofFn fun q : Fin A.stateCount ↦
          Computability.encodeFramedBoolLists
            (List.ofFn fun a : Fin n ↦
              Computability.encodeBinaryNat (A.step q a).val))
    , List.ofFn A.accept ]

/-- Definitional characterization of `encodeFinDFA`. -/
theorem encodeFinDFA_def {n : ℕ} (A : FinDFA (Fin n)) :
    encodeFinDFA A =
      Computability.encodeFramedBoolLists
        [ Computability.encodeBinaryNat A.stateCount
        , Computability.encodeBinaryNat A.start.val
        , Computability.encodeFramedBoolLists
            (List.ofFn fun q : Fin A.stateCount ↦
              Computability.encodeFramedBoolLists
                (List.ofFn fun a : Fin n ↦
                  Computability.encodeBinaryNat (A.step q a).val))
        , List.ofFn A.accept ] := by rfl

/-- `encodeFinDFA` is injective. -/
theorem encodeFinDFA_injective (n : ℕ) : Function.Injective (@encodeFinDFA n) := by
  rintro ⟨m₁, step₁, start₁, acc₁⟩ ⟨m₂, step₂, start₂, acc₂⟩ h
  simp only [encodeFinDFA_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, hstart, hstepEnc, haccEnc⟩
  obtain rfl := Computability.encodeBinaryNat_injective hm
  obtain rfl := Fin.ext (Computability.encodeBinaryNat_injective hstart)
  have hq := List.ofFn_injective (Computability.encodeFramedBoolLists_injective hstepEnc)
  have hstep : step₁ = step₂ := by
    funext q a
    have ha := List.ofFn_injective
      (Computability.encodeFramedBoolLists_injective (congrFun hq q))
    exact Fin.ext (Computability.encodeBinaryNat_injective (congrFun ha a))
  obtain rfl := hstep
  obtain rfl := List.ofFn_injective haccEnc
  rfl

/-! ### Bundled decision-problem instance types -/

/-- A decision-problem instance consisting of a rational finite MDP and a target effect state
set. -/
structure RatMDPEffectInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The finite effect state set. -/
  effect : Finset (Fin mdp.numStates)

/-- Canonical injective binary encoding of `RatMDPEffectInstance`. -/
def encodeRatMDPEffectInstance (I : RatMDPEffectInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [encodeRatFiniteMDP I.mdp, encodeFinsetBitVec I.effect]

/-- Definitional characterization of `encodeRatMDPEffectInstance`. -/
theorem encodeRatMDPEffectInstance_def (I : RatMDPEffectInstance) :
    encodeRatMDPEffectInstance I =
      Computability.encodeFramedBoolLists
        [encodeRatFiniteMDP I.mdp, encodeFinsetBitVec I.effect] := by rfl

/-- `encodeRatMDPEffectInstance` is injective. -/
theorem encodeRatMDPEffectInstance_injective :
    Function.Injective encodeRatMDPEffectInstance := by
  rintro ⟨m₁, e₁⟩ ⟨m₂, e₂⟩ h
  simp only [encodeRatMDPEffectInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  obtain rfl := encodeRatFiniteMDP_injective heq.1
  obtain rfl := encodeFinsetBitVec_injective _ heq.2
  rfl

/-- A decision-problem instance consisting of a rational finite MDP, an effect state set, and a
candidate cause state set. -/
structure RatMDPCauseEffectInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The finite effect state set. -/
  effect : Finset (Fin mdp.numStates)
  /-- The finite cause state set. -/
  cause : Finset (Fin mdp.numStates)

/-- Canonical injective binary encoding of `RatMDPCauseEffectInstance`. -/
def encodeRatMDPCauseEffectInstance (I : RatMDPCauseEffectInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [encodeRatFiniteMDP I.mdp, encodeFinsetBitVec I.effect, encodeFinsetBitVec I.cause]

/-- Definitional characterization of `encodeRatMDPCauseEffectInstance`. -/
theorem encodeRatMDPCauseEffectInstance_def (I : RatMDPCauseEffectInstance) :
    encodeRatMDPCauseEffectInstance I =
      Computability.encodeFramedBoolLists
        [encodeRatFiniteMDP I.mdp, encodeFinsetBitVec I.effect, encodeFinsetBitVec I.cause] := by
  rfl

/-- `encodeRatMDPCauseEffectInstance` is injective. -/
theorem encodeRatMDPCauseEffectInstance_injective :
    Function.Injective encodeRatMDPCauseEffectInstance := by
  rintro ⟨m₁, e₁, c₁⟩ ⟨m₂, e₂, c₂⟩ h
  simp only [encodeRatMDPCauseEffectInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, he, hc⟩
  obtain rfl := encodeRatFiniteMDP_injective hm
  obtain rfl := encodeFinsetBitVec_injective _ he
  obtain rfl := encodeFinsetBitVec_injective _ hc
  rfl

/-- A decision-problem instance consisting of a rational finite MDP, an effect state set, and a
rational threshold. -/
structure RatMDPThresholdInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The finite effect state set. -/
  effect : Finset (Fin mdp.numStates)
  /-- The rational threshold value. -/
  threshold : ℚ

/-- Canonical injective binary encoding of `RatMDPThresholdInstance`. -/
def encodeRatMDPThresholdInstance (I : RatMDPThresholdInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [ encodeRatFiniteMDP I.mdp
    , encodeFinsetBitVec I.effect
    , Computability.encodeFramedBoolLists
        [Computability.encodeBinaryInt I.threshold.num,
          Computability.encodeBinaryNat I.threshold.den] ]

/-- Definitional characterization of `encodeRatMDPThresholdInstance`. -/
theorem encodeRatMDPThresholdInstance_def (I : RatMDPThresholdInstance) :
    encodeRatMDPThresholdInstance I =
      Computability.encodeFramedBoolLists
        [ encodeRatFiniteMDP I.mdp
        , encodeFinsetBitVec I.effect
        , Computability.encodeFramedBoolLists
            [ Computability.encodeBinaryInt I.threshold.num
            , Computability.encodeBinaryNat I.threshold.den ] ] := by rfl

/-- `encodeRatMDPThresholdInstance` is injective. -/
theorem encodeRatMDPThresholdInstance_injective :
    Function.Injective encodeRatMDPThresholdInstance := by
  rintro ⟨m₁, e₁, t₁⟩ ⟨m₂, e₂, t₂⟩ h
  simp only [encodeRatMDPThresholdInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, he, ht⟩
  obtain rfl := encodeRatFiniteMDP_injective hm
  obtain rfl := encodeFinsetBitVec_injective _ he
  obtain rfl := encodeRatPair_injective ht
  rfl

/-- A decision-problem instance consisting of a rational finite MDP and a finite-indexed
deterministic Rabin automaton over its state space. -/
structure RatMDPDRAInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The deterministic Rabin automaton reading MDP states. -/
  dra : FinDRA mdp.numStates

/-- Canonical injective binary encoding of `RatMDPDRAInstance`. -/
def encodeRatMDPDRAInstance (I : RatMDPDRAInstance) : List Bool :=
  Computability.encodeFramedBoolLists [encodeRatFiniteMDP I.mdp, encodeFinDRA I.dra]

/-- Definitional characterization of `encodeRatMDPDRAInstance`. -/
theorem encodeRatMDPDRAInstance_def (I : RatMDPDRAInstance) :
    encodeRatMDPDRAInstance I =
      Computability.encodeFramedBoolLists [encodeRatFiniteMDP I.mdp, encodeFinDRA I.dra] := by rfl

/-- `encodeRatMDPDRAInstance` is injective. -/
theorem encodeRatMDPDRAInstance_injective :
    Function.Injective encodeRatMDPDRAInstance := by
  rintro ⟨m₁, d₁⟩ ⟨m₂, d₂⟩ h
  simp only [encodeRatMDPDRAInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  obtain rfl := encodeRatFiniteMDP_injective heq.1
  obtain rfl := encodeFinDRA_injective _ heq.2
  rfl

/-- A decision-problem instance consisting of a rational finite MDP, a deterministic Rabin
automaton over its state space, and a candidate cause state set. -/
structure RatMDPDRACauseInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The deterministic Rabin automaton reading MDP states. -/
  dra : FinDRA mdp.numStates
  /-- The finite cause state set. -/
  cause : Finset (Fin mdp.numStates)

/-- Canonical injective binary encoding of `RatMDPDRACauseInstance`. -/
def encodeRatMDPDRACauseInstance (I : RatMDPDRACauseInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [encodeRatFiniteMDP I.mdp, encodeFinDRA I.dra, encodeFinsetBitVec I.cause]

/-- Definitional characterization of `encodeRatMDPDRACauseInstance`. -/
theorem encodeRatMDPDRACauseInstance_def (I : RatMDPDRACauseInstance) :
    encodeRatMDPDRACauseInstance I =
      Computability.encodeFramedBoolLists
        [encodeRatFiniteMDP I.mdp, encodeFinDRA I.dra, encodeFinsetBitVec I.cause] := by rfl

/-- `encodeRatMDPDRACauseInstance` is injective. -/
theorem encodeRatMDPDRACauseInstance_injective :
    Function.Injective encodeRatMDPDRACauseInstance := by
  rintro ⟨m₁, d₁, c₁⟩ ⟨m₂, d₂, c₂⟩ h
  simp only [encodeRatMDPDRACauseInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, hd, hc⟩
  obtain rfl := encodeRatFiniteMDP_injective hm
  obtain rfl := encodeFinDRA_injective _ hd
  obtain rfl := encodeFinsetBitVec_injective _ hc
  rfl

/-- A decision-problem instance consisting of a rational finite MDP, a deterministic Rabin
automaton, and a deterministic finite automaton over its state space. -/
structure RatMDPDRADFAInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The deterministic Rabin automaton reading MDP states. -/
  dra : FinDRA mdp.numStates
  /-- The deterministic finite automaton reading MDP states. -/
  dfa : FinDFA (Fin mdp.numStates)

/-- Canonical injective binary encoding of `RatMDPDRADFAInstance`. -/
def encodeRatMDPDRADFAInstance (I : RatMDPDRADFAInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [encodeRatFiniteMDP I.mdp, encodeFinDRA I.dra, encodeFinDFA I.dfa]

/-- Definitional characterization of `encodeRatMDPDRADFAInstance`. -/
theorem encodeRatMDPDRADFAInstance_def (I : RatMDPDRADFAInstance) :
    encodeRatMDPDRADFAInstance I =
      Computability.encodeFramedBoolLists
        [encodeRatFiniteMDP I.mdp, encodeFinDRA I.dra, encodeFinDFA I.dfa] := by rfl

/-- `encodeRatMDPDRADFAInstance` is injective. -/
theorem encodeRatMDPDRADFAInstance_injective :
    Function.Injective encodeRatMDPDRADFAInstance := by
  rintro ⟨m₁, d₁, f₁⟩ ⟨m₂, d₂, f₂⟩ h
  simp only [encodeRatMDPDRADFAInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, hd, hf⟩
  obtain rfl := encodeRatFiniteMDP_injective hm
  obtain rfl := encodeFinDRA_injective _ hd
  obtain rfl := encodeFinDFA_injective _ hf
  rfl

/-- A decision-problem instance consisting of a rational finite MDP, a deterministic Rabin
automaton over its state space, and a rational threshold. -/
structure RatMDPDRAThresholdInstance : Type where
  /-- The underlying rational finite MDP. -/
  mdp : RatFiniteMDP
  /-- The deterministic Rabin automaton reading MDP states. -/
  dra : FinDRA mdp.numStates
  /-- The rational threshold value. -/
  threshold : ℚ

/-- Canonical injective binary encoding of `RatMDPDRAThresholdInstance`. -/
def encodeRatMDPDRAThresholdInstance (I : RatMDPDRAThresholdInstance) : List Bool :=
  Computability.encodeFramedBoolLists
    [ encodeRatFiniteMDP I.mdp
    , encodeFinDRA I.dra
    , Computability.encodeFramedBoolLists
        [Computability.encodeBinaryInt I.threshold.num,
          Computability.encodeBinaryNat I.threshold.den] ]

/-- Definitional characterization of `encodeRatMDPDRAThresholdInstance`. -/
theorem encodeRatMDPDRAThresholdInstance_def (I : RatMDPDRAThresholdInstance) :
    encodeRatMDPDRAThresholdInstance I =
      Computability.encodeFramedBoolLists
        [ encodeRatFiniteMDP I.mdp
        , encodeFinDRA I.dra
        , Computability.encodeFramedBoolLists
            [ Computability.encodeBinaryInt I.threshold.num
            , Computability.encodeBinaryNat I.threshold.den ] ] := by rfl

/-- `encodeRatMDPDRAThresholdInstance` is injective. -/
theorem encodeRatMDPDRAThresholdInstance_injective :
    Function.Injective encodeRatMDPDRAThresholdInstance := by
  rintro ⟨m₁, d₁, t₁⟩ ⟨m₂, d₂, t₂⟩ h
  simp only [encodeRatMDPDRAThresholdInstance_def] at h
  have heq := Computability.encodeFramedBoolLists_injective h
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hm, hd, ht⟩
  obtain rfl := encodeRatFiniteMDP_injective hm
  obtain rfl := encodeFinDRA_injective _ hd
  obtain rfl := encodeRatPair_injective ht
  rfl

/-! ### Non-degenerate witness -/

/-- An explicit 3-state, 2-action rational finite MDP with non-terminal states `0` (two enabled
branching actions with rational probabilities `1/2`, `1/2`) and `1` (one enabled deterministic
action), and terminal state `2`. -/
@[expose] def exampleRatFiniteMDP : RatFiniteMDP where
  numStates := 3
  numActions := 2
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => (1 : ℚ) / 2
    | 0, 0, 2 => (1 : ℚ) / 2
    | 0, 1, 0 => (1 : ℚ) / 2
    | 0, 1, 1 => (1 : ℚ) / 2
    | 1, 0, 2 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `exampleRatFiniteMDP` has `3` states. -/
@[simp]
theorem exampleRatFiniteMDP_numStates : exampleRatFiniteMDP.numStates = 3 := by rfl

/-- `exampleRatFiniteMDP` has `2` actions. -/
@[simp]
theorem exampleRatFiniteMDP_numActions : exampleRatFiniteMDP.numActions = 2 := by rfl

/-- `exampleRatFiniteMDP.toFiniteMDP` is not a Markov chain because its initial state has two
distinct enabled actions. -/
theorem exampleRatFiniteMDP_not_isMDPMarkovChain :
    ¬ exampleRatFiniteMDP.toFiniteMDP.IsMDPMarkovChain := by
  rw [EnabledFiniteMDP.isMarkovChain_iff]
  intro hmc
  have ha0 : (⟨0, by simp⟩ : Fin exampleRatFiniteMDP.numActions) ∈
      exampleRatFiniteMDP.toFiniteMDP.enabled exampleRatFiniteMDP.init := by
    rw [RatFiniteMDP.toFiniteMDP_mem_enabled_iff]
    let f : Fin 3 → Fin 2 → Fin 3 → ℚ := exampleRatFiniteMDP.trans
    exact (by rw [Fin.sum_univ_three]; dsimp only [f, exampleRatFiniteMDP]; norm_num :
      (∑ t : Fin 3, f 0 0 t) = 1)
  have ha1 : (⟨1, by simp⟩ : Fin exampleRatFiniteMDP.numActions) ∈
      exampleRatFiniteMDP.toFiniteMDP.enabled exampleRatFiniteMDP.init := by
    rw [RatFiniteMDP.toFiniteMDP_mem_enabled_iff]
    let f : Fin 3 → Fin 2 → Fin 3 → ℚ := exampleRatFiniteMDP.trans
    exact (by rw [Fin.sum_univ_three]; dsimp only [f, exampleRatFiniteMDP]; norm_num :
      (∑ t : Fin 3, f 0 1 t) = 1)
  have hEq := hmc exampleRatFiniteMDP.init ha0 ha1
  have hval := congrArg Fin.val hEq
  simp at hval

/-- `exampleRatFiniteMDP.toFiniteMDP` has both a non-terminal state and a terminal state. -/
theorem exampleRatFiniteMDP_exists_nonTerminal_and_terminal :
    (∃ s, ¬ exampleRatFiniteMDP.toFiniteMDP.IsMDPTerminal s) ∧
      (∃ s, exampleRatFiniteMDP.toFiniteMDP.IsMDPTerminal s) := by
  constructor
  · refine ⟨exampleRatFiniteMDP.init, ?_⟩
    rw [EnabledFiniteMDP.not_isMDPTerminal_iff_nonempty]
    refine ⟨⟨0, by simp⟩, ?_⟩
    rw [RatFiniteMDP.toFiniteMDP_mem_enabled_iff]
    let f : Fin 3 → Fin 2 → Fin 3 → ℚ := exampleRatFiniteMDP.trans
    exact (by rw [Fin.sum_univ_three]; dsimp only [f, exampleRatFiniteMDP]; norm_num :
      (∑ t : Fin 3, f 0 0 t) = 1)
  · refine ⟨⟨2, by simp⟩, ?_⟩
    rw [RatFiniteMDP.toFiniteMDP_isTerminal_iff]
    intro a
    dsimp only [exampleRatFiniteMDP] at a ⊢
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    fin_cases a <;> fin_cases t <;> rfl

/-- Every state of `exampleRatFiniteMDP.toFiniteMDP` is reachable from its initial state. -/
theorem exampleRatFiniteMDP_allStatesReachable :
    exampleRatFiniteMDP.toFiniteMDP.AllStatesReachable := by
  rw [EnabledFiniteMDP.allStatesReachable_iff]
  intro s
  have h01 : exampleRatFiniteMDP.toFiniteMDP.MDPReachable
      (⟨0, by simp⟩ : Fin exampleRatFiniteMDP.numStates)
      (⟨1, by simp⟩ : Fin exampleRatFiniteMDP.numStates) :=
    exampleRatFiniteMDP.toFiniteMDP.mdpReachable_of_trans_pos (a := ⟨0, by simp⟩) (by
      rw [RatFiniteMDP.toFiniteMDP_trans]
      dsimp only [exampleRatFiniteMDP]
      norm_num)
  have h02 : exampleRatFiniteMDP.toFiniteMDP.MDPReachable
      (⟨0, by simp⟩ : Fin exampleRatFiniteMDP.numStates)
      (⟨2, by simp⟩ : Fin exampleRatFiniteMDP.numStates) :=
    exampleRatFiniteMDP.toFiniteMDP.mdpReachable_of_trans_pos (a := ⟨0, by simp⟩) (by
      rw [RatFiniteMDP.toFiniteMDP_trans]
      dsimp only [exampleRatFiniteMDP]
      norm_num)
  change exampleRatFiniteMDP.toFiniteMDP.MDPReachable (⟨0, by simp⟩ : Fin 3) s
  fin_cases s
  · exact exampleRatFiniteMDP.toFiniteMDP.mdpReachable_refl _
  · exact h01
  · exact h02

/-- The binary encoding of `exampleRatFiniteMDP` has strictly positive bit length. -/
theorem encodeRatFiniteMDP_exampleRatFiniteMDP_length_pos :
    0 < (encodeRatFiniteMDP exampleRatFiniteMDP).length :=
  length_encodeRatFiniteMDP_pos exampleRatFiniteMDP

/-- Distinct rational MDPs admit distinct binary encodings, witnessed by `exampleRatFiniteMDP` and
a one-state rational MDP. -/
theorem exists_distinct_ratFiniteMDP_encodings :
    ∃ R₁ R₂ : RatFiniteMDP, R₁ ≠ R₂ ∧ encodeRatFiniteMDP R₁ ≠ encodeRatFiniteMDP R₂ := by
  let R₂ : RatFiniteMDP :=
    { numStates := 1
      numActions := 1
      init := 0
      trans := fun _ _ _ ↦ 0
      trans_nonneg := fun _ _ _ ↦ le_rfl
      trans_sum_zero_or_one := fun _ _ ↦ Or.inl (by simp) }
  have hne : exampleRatFiniteMDP ≠ R₂ := by
    intro h
    have hns := congrArg RatFiniteMDP.numStates h
    simp [R₂] at hns
  exact ⟨exampleRatFiniteMDP, R₂, hne, fun h ↦ hne (encodeRatFiniteMDP_injective h)⟩

end ProbabilityTheory
