module

public import PaperLib.Computability.TMComputable.FinitaryTM
public import PaperLib.Computability.TMComputable.UnaryTape
public import Mathlib.Data.Fintype.Sum

/-!
# Infinite-Time Turing Machine Control States, Configurations, and Single-Step Dynamics

This module develops the control state spaces, machine structures, configurations, single-step
transition operators, and canonical machine embeddings for deterministic $1$-tape and $3$-tape
Infinite-Time Turing Machines (ITTMs) over one-way infinite binary tapes $\mathbb{N} \to
\mathrm{Bool}$:

- Transfinite control states (`ITTMState`) of cardinality $n + 2$ (`ITTMState.card`), consisting of
  the halting state `ITTMState.halt`, the limit state `ITTMState.limit` entered at limit ordinals,
  and $n$ working states `ITTMState.work` $i$ for $i \in \mathrm{Fin}\, n$, together with the
  injective inclusion `FinitaryTMState.toITTMState` of classical finitary control states.
- Active (non-halting) control states (`ITTMActiveState`) of cardinality $n + 1$
  (`ITTMActiveState.card`) and their injective inclusion `ITTMActiveState.toState` into
  `ITTMState`.
- $1$-tape Infinite-Time Turing Machines (`ITTM1`) with $n$ working states, initial configurations
  (`ITTM1.initConfig`), single-step dynamics (`ITTM1.step`) with head/tape locality bounds
  (`ITTM1.step_head_le`, `ITTM1.step_tape_eq_of_ne_head`), and the injective single-step-commuting
  embedding `FinitaryTM.toITTM1` (`FinitaryTM.step_toITTM1`) of classical finitary machines.
- $3$-tape configurations (`ITTM3Config`) and $3$-tape Infinite-Time Turing Machines (`ITTM3`) with
  shared head position across input, scratch, and output tapes, initial configurations
  (`ITTM3.initConfigTapes`, `ITTM3.initConfig`), single-step dynamics (`ITTM3.step`) with locality
  bounds, and the canonical injective embedding `ITTM1.toITTM3` (`ITTM1.step_toITTM3`) preserving
  scratch and output tapes.

## Main declarations

- `ITTMState`, `ITTMState.equivSum`, `ITTMState.card`, `ITTMState.nontrivial`: transfinite control
  state space of cardinality $n + 2$.
- `FinitaryTMState.toITTMState`, `FinitaryTMState.toITTMState_injective`: canonical inclusion of
  finitary control states into `ITTMState`.
- `ITTMActiveState`, `ITTMActiveState.equivOptionFin`, `ITTMActiveState.card`,
  `ITTMActiveState.toState`: active control states of cardinality $n + 1$ and state inclusion.
- `ITTM1`, `ITTM1.equivProd`, `ITTM1.initConfig`, `ITTM1.step`: $1$-tape ITTMs and single-step
  dynamics on `OneTapeTMConfig (ITTMState n)`.
- `FinitaryTM.toITTM1`, `FinitaryTM.toITTM1_injective`, `FinitaryTM.step_toITTM1`: canonical
  single-step-preserving embedding of `FinitaryTM n` into `ITTM1 n`.
- `ITTM3Config`, `ITTM3`, `ITTM3.equivUncurry`, `ITTM3.initConfigTapes`, `ITTM3.initConfig`,
  `ITTM3.step`: $3$-tape ITTM configurations, machines, and single-step dynamics.
- `ITTM1.toITTM3`, `ITTM1.toITTM3_injective`, `ITTM1.step_toITTM3`: canonical embedding of
  `ITTM1 n` into `ITTM3 n` acting on the input tape while fixing scratch and output tapes.
-/

@[expose] public section

section ITTMState

/-- Control states of an Infinite-Time Turing Machine with $n$ working states: the halting state
`ITTMState.halt`, the distinguished limit state `ITTMState.limit` entered at limit ordinals, and
$n$ working states `ITTMState.work` $i$ for $i \in \mathrm{Fin}\, n$. -/
inductive ITTMState (n : ℕ) : Type
  /-- Distinguished halting control state. -/
  | halt : ITTMState n
  /-- Distinguished limit control state entered at limit ordinal stages. -/
  | limit : ITTMState n
  /-- Working control state indexed by $i \in \mathrm{Fin}\, n$. -/
  | work : Fin n → ITTMState n
  deriving DecidableEq, Repr

namespace ITTMState

/-- Canonical `Inhabited` instance on `ITTMState n`, defaulting to `ITTMState.halt`. -/
instance instInhabited {n : ℕ} : Inhabited (ITTMState n) :=
  ⟨.halt⟩

/-- Equivalence between `ITTMState n` and $\mathrm{Bool} \oplus \mathrm{Fin}\, n$, mapping
`ITTMState.halt` to `Sum.inl false`, `ITTMState.limit` to `Sum.inl true`, and
`ITTMState.work` $i$ to `Sum.inr` $i$. -/
def equivSum (n : ℕ) : ITTMState n ≃ Bool ⊕ Fin n where
  toFun := fun q ↦
    match q with
    | .halt => Sum.inl false
    | .limit => Sum.inl true
    | .work i => Sum.inr i
  invFun := fun s ↦
    match s with
    | Sum.inl false => .halt
    | Sum.inl true => .limit
    | .inr i => .work i
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with (_ | _) | i <;> rfl

/-- Definitional equality for `ITTMState.equivSum`. -/
lemma equivSum_def (n : ℕ) :
    equivSum n =
      { toFun := fun q ↦
          match q with
          | .halt => Sum.inl false
          | .limit => Sum.inl true
          | .work i => Sum.inr i
        invFun := fun s ↦
          match s with
          | Sum.inl false => .halt
          | Sum.inl true => .limit
          | .inr i => .work i
        left_inv := fun q ↦ by cases q <;> rfl
        right_inv := fun s ↦ by rcases s with (_ | _) | i <;> rfl } := rfl

/-- `ITTMState.equivSum` sends `ITTMState.halt` to `Sum.inl false`. -/
@[simp, grind =]
lemma equivSum_apply_halt (n : ℕ) : equivSum n .halt = Sum.inl false := rfl

/-- `ITTMState.equivSum` sends `ITTMState.limit` to `Sum.inl true`. -/
@[simp, grind =]
lemma equivSum_apply_limit (n : ℕ) : equivSum n .limit = Sum.inl true := rfl

/-- `ITTMState.equivSum` sends `ITTMState.work i` to `Sum.inr i`. -/
@[simp, grind =]
lemma equivSum_apply_work (n : ℕ) (i : Fin n) : equivSum n (.work i) = Sum.inr i := rfl

/-- The inverse of `ITTMState.equivSum` sends `Sum.inl false` to `ITTMState.halt`. -/
@[simp, grind =]
lemma equivSum_symm_apply_inl_false (n : ℕ) : (equivSum n).symm (Sum.inl false) = .halt := rfl

/-- The inverse of `ITTMState.equivSum` sends `Sum.inl true` to `ITTMState.limit`. -/
@[simp, grind =]
lemma equivSum_symm_apply_inl_true (n : ℕ) : (equivSum n).symm (Sum.inl true) = .limit := rfl

/-- The inverse of `ITTMState.equivSum` sends `Sum.inr i` to `ITTMState.work i`. -/
@[simp, grind =]
lemma equivSum_symm_apply_inr (n : ℕ) (i : Fin n) :
    (equivSum n).symm (Sum.inr i) = .work i := rfl

/-- Finite enumeration of `ITTMState n` transported along `ITTMState.equivSum`. -/
instance instFintype {n : ℕ} : Fintype (ITTMState n) :=
  Fintype.ofEquiv (Bool ⊕ Fin n) (equivSum n).symm

/-- The control state space `ITTMState n` has cardinality $n + 2$. -/
@[simp]
theorem card (n : ℕ) : Fintype.card (ITTMState n) = n + 2 := by
  rw [Fintype.card_congr (equivSum n), Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  omega

/-- For every $n \in \mathbb{N}$, `ITTMState n` is nontrivial since `ITTMState.halt` and
`ITTMState.limit` are distinct. -/
theorem nontrivial (n : ℕ) : Nontrivial (ITTMState n) :=
  ⟨⟨.halt, .limit, nofun⟩⟩

end ITTMState

end ITTMState

section FinitaryStateInclusion

namespace FinitaryTMState

/-- Canonical inclusion of classical finitary control states `FinitaryTMState n` into transfinite
control states `ITTMState n`, mapping `FinitaryTMState.halt` to `ITTMState.halt` and
`FinitaryTMState.work` $i$ to `ITTMState.work` $i$ while omitting `ITTMState.limit`. -/
def toITTMState {n : ℕ} : FinitaryTMState n → ITTMState n
  | .halt => .halt
  | .work i => .work i

/-- Definitional equality for `FinitaryTMState.toITTMState`. -/
lemma toITTMState_def {n : ℕ} (q : FinitaryTMState n) :
    q.toITTMState =
      match q with
      | .halt => .halt
      | .work i => .work i := rfl

/-- `FinitaryTMState.toITTMState` maps `FinitaryTMState.halt` to `ITTMState.halt`. -/
@[simp, grind =]
lemma toITTMState_halt {n : ℕ} : (.halt : FinitaryTMState n).toITTMState = .halt := rfl

/-- `FinitaryTMState.toITTMState` maps `FinitaryTMState.work i` to `ITTMState.work i`. -/
@[simp, grind =]
lemma toITTMState_work {n : ℕ} (i : Fin n) :
    (FinitaryTMState.work i).toITTMState = .work i := rfl

/-- The canonical state inclusion `FinitaryTMState.toITTMState` is injective. -/
theorem toITTMState_injective (n : ℕ) : Function.Injective (@FinitaryTMState.toITTMState n) := by
  rintro (_ | i) (_ | j) hq <;> cases hq <;> rfl

/-- Two finitary control states have equal images under `FinitaryTMState.toITTMState` if and only
if they are equal. -/
@[simp, grind =]
lemma toITTMState_inj {n : ℕ} {q₁ q₂ : FinitaryTMState n} :
    q₁.toITTMState = q₂.toITTMState ↔ q₁ = q₂ :=
  (toITTMState_injective n).eq_iff

/-- `q.toITTMState` equals `ITTMState.halt` if and only if `q` is `FinitaryTMState.halt`. -/
@[simp, grind =]
lemma toITTMState_eq_halt_iff {n : ℕ} (q : FinitaryTMState n) :
    q.toITTMState = .halt ↔ q = .halt := by
  cases q <;> simp

/-- `q.toITTMState` equals `ITTMState.work i` if and only if `q` is `FinitaryTMState.work i`. -/
@[simp, grind =]
lemma toITTMState_eq_work_iff {n : ℕ} (q : FinitaryTMState n) (i : Fin n) :
    q.toITTMState = .work i ↔ q = .work i := by
  cases q <;> simp

/-- Every classical finitary control state embeds via `FinitaryTMState.toITTMState` to a state
distinct from `ITTMState.limit`. -/
@[simp]
lemma toITTMState_ne_limit {n : ℕ} (q : FinitaryTMState n) : q.toITTMState ≠ .limit := by
  cases q <;> nofun

end FinitaryTMState

end FinitaryStateInclusion

section ITTMActiveState

/-- Active (non-halting) control states of an $n$-work-state Infinite-Time Turing Machine: either
the limit state `ITTMActiveState.limit` or one of the $n$ working states `ITTMActiveState.work` $i$
for $i \in \mathrm{Fin}\, n$. -/
inductive ITTMActiveState (n : ℕ) : Type
  /-- Active limit control state entered at limit ordinal stages. -/
  | limit : ITTMActiveState n
  /-- Active working control state indexed by $i \in \mathrm{Fin}\, n$. -/
  | work : Fin n → ITTMActiveState n
  deriving DecidableEq, Repr

namespace ITTMActiveState

/-- Canonical `Inhabited` instance on `ITTMActiveState n`, defaulting to
`ITTMActiveState.limit`. -/
instance instInhabited {n : ℕ} : Inhabited (ITTMActiveState n) :=
  ⟨.limit⟩

/-- Equivalence between `ITTMActiveState n` and $\mathrm{Option}\,(\mathrm{Fin}\, n)$, mapping
`ITTMActiveState.limit` to `Option.none` and `ITTMActiveState.work` $i$ to `Option.some` $i$. -/
def equivOptionFin (n : ℕ) : ITTMActiveState n ≃ Option (Fin n) where
  toFun := fun q ↦
    match q with
    | .limit => none
    | .work i => some i
  invFun := fun o ↦
    match o with
    | none => .limit
    | some i => .work i
  left_inv q := by cases q <;> rfl
  right_inv o := by cases o <;> rfl

/-- Definitional equality for `ITTMActiveState.equivOptionFin`. -/
lemma equivOptionFin_def (n : ℕ) :
    equivOptionFin n =
      { toFun := fun q ↦ match q with | .limit => none | .work i => some i
        invFun := fun o ↦ match o with | none => .limit | some i => .work i
        left_inv := fun q ↦ by cases q <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl } := rfl

/-- `ITTMActiveState.equivOptionFin` sends `ITTMActiveState.limit` to `Option.none`. -/
@[simp, grind =]
lemma equivOptionFin_apply_limit (n : ℕ) : equivOptionFin n .limit = none := rfl

/-- `ITTMActiveState.equivOptionFin` sends `ITTMActiveState.work i` to `Option.some i`. -/
@[simp, grind =]
lemma equivOptionFin_apply_work (n : ℕ) (i : Fin n) :
    equivOptionFin n (ITTMActiveState.work i) = some i := rfl

/-- The inverse of `ITTMActiveState.equivOptionFin` sends `Option.none` to
`ITTMActiveState.limit`. -/
@[simp, grind =]
lemma equivOptionFin_symm_apply_none (n : ℕ) : (equivOptionFin n).symm none = .limit := rfl

/-- The inverse of `ITTMActiveState.equivOptionFin` sends `Option.some i` to
`ITTMActiveState.work i`. -/
@[simp, grind =]
lemma equivOptionFin_symm_apply_some (n : ℕ) (i : Fin n) :
    (equivOptionFin n).symm (some i) = ITTMActiveState.work i := rfl

/-- Finite enumeration of `ITTMActiveState n` transported along
`ITTMActiveState.equivOptionFin`. -/
instance instFintype {n : ℕ} : Fintype (ITTMActiveState n) :=
  Fintype.ofEquiv (Option (Fin n)) (equivOptionFin n).symm

/-- The active control state space `ITTMActiveState n` has cardinality $n + 1$. -/
@[simp]
theorem card (n : ℕ) : Fintype.card (ITTMActiveState n) = n + 1 := by
  rw [Fintype.card_congr (equivOptionFin n), Fintype.card_option, Fintype.card_fin]

/-- For $n > 0$, `ITTMActiveState n` is nontrivial since `ITTMActiveState.limit` and
`ITTMActiveState.work` $0$ are distinct. -/
theorem nontrivial_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (ITTMActiveState n) :=
  ⟨⟨.limit, .work ⟨0, hn⟩, nofun⟩⟩

/-- Canonical inclusion of an active control state in `ITTMActiveState n` into `ITTMState n`. -/
def toState {n : ℕ} : ITTMActiveState n → ITTMState n
  | .limit => .limit
  | .work i => .work i

/-- Definitional equality for `ITTMActiveState.toState`. -/
lemma toState_def {n : ℕ} (q : ITTMActiveState n) :
    q.toState =
      match q with
      | .limit => .limit
      | .work i => .work i := rfl

/-- `ITTMActiveState.toState` maps `ITTMActiveState.limit` to `ITTMState.limit`. -/
@[simp, grind =]
lemma toState_limit {n : ℕ} : (.limit : ITTMActiveState n).toState = .limit := rfl

/-- `ITTMActiveState.toState` maps `ITTMActiveState.work i` to `ITTMState.work i`. -/
@[simp, grind =]
lemma toState_work {n : ℕ} (i : Fin n) : (ITTMActiveState.work i).toState = .work i := rfl

/-- The inclusion `ITTMActiveState.toState` into `ITTMState n` is injective. -/
theorem toState_injective (n : ℕ) : Function.Injective (@ITTMActiveState.toState n) := by
  rintro (_ | i) (_ | j) hq <;> cases hq <;> rfl

/-- Two active control states have equal images under `ITTMActiveState.toState` if and only if
they are equal. -/
@[simp, grind =]
lemma toState_inj {n : ℕ} {q₁ q₂ : ITTMActiveState n} :
    q₁.toState = q₂.toState ↔ q₁ = q₂ :=
  (toState_injective n).eq_iff

/-- `q.toState` equals `ITTMState.limit` if and only if `q` is `ITTMActiveState.limit`. -/
@[simp, grind =]
lemma toState_eq_limit_iff {n : ℕ} (q : ITTMActiveState n) :
    q.toState = .limit ↔ q = .limit := by
  cases q <;> simp

/-- `q.toState` equals `ITTMState.work i` if and only if `q` is `ITTMActiveState.work i`. -/
@[simp, grind =]
lemma toState_eq_work_iff {n : ℕ} (q : ITTMActiveState n) (i : Fin n) :
    q.toState = .work i ↔ q = .work i := by
  cases q <;> simp

/-- Every active control state in `ITTMActiveState n` embeds via `ITTMActiveState.toState` to a
state distinct from `ITTMState.halt`. -/
@[simp]
lemma toState_ne_halt {n : ℕ} (q : ITTMActiveState n) : q.toState ≠ .halt := by
  cases q <;> nofun

end ITTMActiveState

end ITTMActiveState

section OneTapeMachines

/-- A deterministic $1$-tape Infinite-Time Turing Machine with $n$ working states on a one-way
infinite binary tape $\mathbb{N} \to \mathrm{Bool}$, specified by an initial control state
`ITTM1.initState` and an active-state transition table `ITTM1.trans`. -/
@[ext]
structure ITTM1 (n : ℕ) where
  /-- Initial control state of the $1$-tape ITTM. -/
  initState : ITTMState n
  /-- Transition function mapping an active control state and scanned bit to the next control
  state, written bit, and head movement direction. -/
  trans : ITTMActiveState n → Bool → ITTMState n × Bool × HeadDir
  deriving DecidableEq

namespace ITTM1

/-- Default $1$-tape ITTM starting in `ITTMState.halt` and mapping all transitions to
`(.halt, false, .stay)`. -/
instance instInhabited {n : ℕ} : Inhabited (ITTM1 n) :=
  ⟨⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩⟩

/-- Equivalence between `ITTM1 n` and the product of its initial-state type and transition table
type. -/
def equivProd (n : ℕ) :
    ITTM1 n ≃ ITTMState n × (ITTMActiveState n → Bool → ITTMState n × Bool × HeadDir) where
  toFun M := (M.initState, M.trans)
  invFun p := ⟨p.1, p.2⟩
  left_inv M := by cases M; rfl
  right_inv p := by cases p; rfl

/-- Definitional equality for `ITTM1.equivProd`. -/
lemma equivProd_def (n : ℕ) :
    ITTM1.equivProd n =
      { toFun := fun M : ITTM1 n ↦ (M.initState, M.trans)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun M ↦ by cases M; rfl
        right_inv := fun p ↦ by cases p; rfl } := rfl

/-- `ITTM1.equivProd` unpacks a $1$-tape ITTM $M$ into `(M.initState, M.trans)`. -/
@[simp, grind =]
lemma equivProd_apply (n : ℕ) (M : ITTM1 n) :
    equivProd n M = (M.initState, M.trans) := rfl

/-- The inverse of `ITTM1.equivProd` bundles `(p.1, p.2)` into a $1$-tape ITTM. -/
@[simp, grind =]
lemma equivProd_symm_apply (n : ℕ)
    (p : ITTMState n × (ITTMActiveState n → Bool → ITTMState n × Bool × HeadDir)) :
    (equivProd n).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite enumeration of all $n$-work-state $1$-tape ITTMs `ITTM1 n` via `ITTM1.equivProd`. -/
instance instFintype {n : ℕ} : Fintype (ITTM1 n) :=
  Fintype.ofEquiv _ (equivProd n).symm

/-- For every $n \in \mathbb{N}$, `ITTM1 n` is nontrivial since `ITTM1.initState` can be
`ITTMState.halt` or `ITTMState.limit`. -/
theorem nontrivial (n : ℕ) : Nontrivial (ITTM1 n) :=
  ⟨⟨⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩,
    ⟨.limit, fun _ _ ↦ (.halt, false, .stay)⟩,
    fun h ↦ by nomatch congrArg ITTM1.initState h⟩⟩

/-- Initial configuration of a $1$-tape ITTM $M$ on an input tape
$\mathrm{input} : \mathbb{N} \to \mathrm{Bool}$, starting in `M.initState` with head at cell $0$. -/
def initConfig {n : ℕ} (M : ITTM1 n) (input : ℕ → Bool) : OneTapeTMConfig (ITTMState n) :=
  ⟨M.initState, 0, input⟩

/-- Definitional equality for `ITTM1.initConfig`. -/
lemma initConfig_def {n : ℕ} (M : ITTM1 n) (input : ℕ → Bool) :
    M.initConfig input = ⟨M.initState, 0, input⟩ := rfl

/-- The control state of `M.initConfig input` is `M.initState`. -/
@[simp, grind =]
lemma initConfig_state {n : ℕ} (M : ITTM1 n) (input : ℕ → Bool) :
    (M.initConfig input).state = M.initState := rfl

/-- The head position of `M.initConfig input` is $0$. -/
@[simp, grind =]
lemma initConfig_head {n : ℕ} (M : ITTM1 n) (input : ℕ → Bool) :
    (M.initConfig input).head = 0 := rfl

/-- The tape of `M.initConfig input` is `input`. -/
@[simp, grind =]
lemma initConfig_tape {n : ℕ} (M : ITTM1 n) (input : ℕ → Bool) :
    (M.initConfig input).tape = input := rfl

/-- Single-step transition of a $1$-tape ITTM $M$ on a $1$-tape configuration $c$. Halting
configurations remain fixed; limit and working configurations apply `M.trans` to the scanned bit
at `c.head`, update the tape at `c.head`, and move the head. -/
def step {n : ℕ} (M : ITTM1 n) (c : OneTapeTMConfig (ITTMState n)) :
    OneTapeTMConfig (ITTMState n) :=
  match c.state with
  | .halt => c
  | .limit =>
    let res := M.trans .limit (c.tape c.head)
    ⟨res.1, res.2.2.move c.head, Function.update c.tape c.head res.2.1⟩
  | .work i =>
    let res := M.trans (.work i) (c.tape c.head)
    ⟨res.1, res.2.2.move c.head, Function.update c.tape c.head res.2.1⟩

/-- Definitional equality for `ITTM1.step`. -/
lemma step_def {n : ℕ} (M : ITTM1 n) (c : OneTapeTMConfig (ITTMState n)) :
    M.step c =
      match c.state with
      | .halt => c
      | .limit =>
        let res := M.trans .limit (c.tape c.head)
        ⟨res.1, res.2.2.move c.head, Function.update c.tape c.head res.2.1⟩
      | .work i =>
        let res := M.trans (.work i) (c.tape c.head)
        ⟨res.1, res.2.2.move c.head, Function.update c.tape c.head res.2.1⟩ := rfl

/-- `ITTM1.step` fixes any configuration in `ITTMState.halt`. -/
@[simp, grind =]
lemma step_halt {n : ℕ} (M : ITTM1 n) (h : ℕ) (T : ℕ → Bool) :
    M.step ⟨.halt, h, T⟩ = ⟨.halt, h, T⟩ := rfl

/-- `ITTM1.step` fixes any configuration `c` whose control state is `ITTMState.halt`. -/
@[simp]
lemma step_of_state_eq_halt {n : ℕ} (M : ITTM1 n) {c : OneTapeTMConfig (ITTMState n)}
    (hc : c.state = .halt) : M.step c = c := by
  rcases c with ⟨q, h, T⟩
  dsimp at hc
  subst hc
  rfl

/-- Explicit single-step update of a $1$-tape ITTM $M$ in `ITTMState.limit`. -/
@[simp, grind =]
lemma step_limit {n : ℕ} (M : ITTM1 n) (h : ℕ) (T : ℕ → Bool) :
    M.step ⟨.limit, h, T⟩ =
      ⟨(M.trans .limit (T h)).1, (M.trans .limit (T h)).2.2.move h,
        Function.update T h (M.trans .limit (T h)).2.1⟩ := rfl

/-- Explicit single-step update of a $1$-tape ITTM $M$ in working state `ITTMState.work i`. -/
@[simp, grind =]
lemma step_work {n : ℕ} (M : ITTM1 n) (i : Fin n) (h : ℕ) (T : ℕ → Bool) :
    M.step ⟨.work i, h, T⟩ =
      ⟨(M.trans (.work i) (T h)).1, (M.trans (.work i) (T h)).2.2.move h,
        Function.update T h (M.trans (.work i) (T h)).2.1⟩ := rfl

/-- Explicit single-step update of a $1$-tape ITTM $M$ in any active control state `q.toState`. -/
@[simp, grind =]
lemma step_active {n : ℕ} (M : ITTM1 n) (q : ITTMActiveState n) (h : ℕ) (T : ℕ → Bool) :
    M.step ⟨q.toState, h, T⟩ =
      ⟨(M.trans q (T h)).1, (M.trans q (T h)).2.2.move h,
        Function.update T h (M.trans q (T h)).2.1⟩ := by
  cases q <;> rfl

/-- A single transition of a $1$-tape ITTM $M$ increases the head cell position by at most $1$. -/
theorem step_head_le {n : ℕ} (M : ITTM1 n) (c : OneTapeTMConfig (ITTMState n)) :
    (M.step c).head ≤ c.head + 1 := by
  rcases c with ⟨_ | _ | _, h, T⟩
  · exact Nat.le_add_right h 1
  · exact HeadDir.move_le_succ _ h
  · exact HeadDir.move_le_succ _ h

/-- A single transition of a $1$-tape ITTM $M$ leaves every tape cell distinct from
`OneTapeTMConfig.head` unchanged. -/
theorem step_tape_eq_of_ne_head {n : ℕ} (M : ITTM1 n) (c : OneTapeTMConfig (ITTMState n))
    {j : ℕ} (hj : j ≠ c.head) :
    (M.step c).tape j = c.tape j := by
  rcases c with ⟨_ | _ | _, h, T⟩
  · rfl
  · exact Function.update_of_ne hj _ _
  · exact Function.update_of_ne hj _ _

end ITTM1

end OneTapeMachines

section FinitaryOneTapeEmbedding

namespace FinitaryTM

/-- Canonical embedding of an $n$-work-state classical finitary Turing machine $M$ into `ITTM1 n`,
mapping `ITTMActiveState.limit` to `(.halt, false, .stay)` and lifting working transitions via
`FinitaryTMState.toITTMState`. -/
def toITTM1 {n : ℕ} (M : FinitaryTM n) : ITTM1 n where
  initState := M.initState.toITTMState
  trans := fun q b ↦
    match q with
    | .limit => (.halt, false, .stay)
    | .work i => ((M.trans i b).1.toITTMState, (M.trans i b).2.1, (M.trans i b).2.2)

/-- Definitional equality for `FinitaryTM.toITTM1`. -/
lemma toITTM1_def {n : ℕ} (M : FinitaryTM n) :
    M.toITTM1 =
      { initState := M.initState.toITTMState
        trans := fun q b ↦
          match q with
          | .limit => (.halt, false, .stay)
          | .work i => ((M.trans i b).1.toITTMState, (M.trans i b).2.1, (M.trans i b).2.2) } := rfl

/-- The initial state of `M.toITTM1` is `M.initState.toITTMState`. -/
@[simp, grind =]
lemma toITTM1_initState {n : ℕ} (M : FinitaryTM n) :
    M.toITTM1.initState = M.initState.toITTMState := rfl

/-- In `ITTMActiveState.limit`, `M.toITTM1` transitions to `(.halt, false, .stay)`. -/
@[simp, grind =]
lemma toITTM1_trans_limit {n : ℕ} (M : FinitaryTM n) (b : Bool) :
    M.toITTM1.trans .limit b = (.halt, false, .stay) := rfl

/-- In working state `ITTMActiveState.work i`, `M.toITTM1` executes `M.trans i b` with next state
lifted via `FinitaryTMState.toITTMState`. -/
@[simp, grind =]
lemma toITTM1_trans_work {n : ℕ} (M : FinitaryTM n) (i : Fin n) (b : Bool) :
    M.toITTM1.trans (.work i) b =
      ((M.trans i b).1.toITTMState, (M.trans i b).2.1, (M.trans i b).2.2) := rfl

/-- The canonical machine embedding `FinitaryTM.toITTM1` is injective. -/
theorem toITTM1_injective (n : ℕ) : Function.Injective (@FinitaryTM.toITTM1 n) := by
  intro M₁ M₂ hM
  ext : 1
  · exact FinitaryTMState.toITTMState_injective n (congrArg ITTM1.initState hM)
  · funext i b
    have ht : M₁.toITTM1.trans (.work i) b = M₂.toITTM1.trans (.work i) b :=
      congrFun (congrFun (congrArg ITTM1.trans hM) (.work i)) b
    exact Prod.ext
      (FinitaryTMState.toITTMState_injective n (congrArg Prod.fst ht))
      (Prod.ext (congrArg (fun x ↦ x.2.1) ht) (congrArg (fun x ↦ x.2.2) ht))

/-- Two classical finitary Turing machines have equal images under `FinitaryTM.toITTM1` if and
only if they are equal. -/
@[simp, grind =]
lemma toITTM1_inj {n : ℕ} {M₁ M₂ : FinitaryTM n} :
    M₁.toITTM1 = M₂.toITTM1 ↔ M₁ = M₂ :=
  (toITTM1_injective n).eq_iff

/-- Single-step commutation between `FinitaryTM.step` and `ITTM1.step` along
`FinitaryTM.toITTM1` and `FinitaryTMState.toITTMState`. -/
@[simp, grind =]
theorem step_toITTM1 {n : ℕ} (M : FinitaryTM n) (c : OneTapeTMConfig (FinitaryTMState n)) :
    M.toITTM1.step ⟨c.state.toITTMState, c.head, c.tape⟩ =
      ⟨(M.step c).state.toITTMState, (M.step c).head, (M.step c).tape⟩ := by
  let emb : OneTapeTMConfig (FinitaryTMState n) → OneTapeTMConfig (ITTMState n) :=
    fun d ↦ ⟨d.state.toITTMState, d.head, d.tape⟩
  rcases c with ⟨_ | i, h, T⟩
  · exact (M.toITTM1.step_halt h T).trans (congrArg emb (M.step_halt h T).symm)
  · exact (M.toITTM1.step_work i h T).trans (congrArg emb (M.step_work i h T).symm)

end FinitaryTM

end FinitaryOneTapeEmbedding

section ThreeTapeMachines

/-- Configuration of a $3$-tape Infinite-Time Turing Machine over a control state type $Q$, with a
shared read/write head cell position `ITTM3Config.head` in $\mathbb{N}$ across input, scratch, and
output binary tapes $\mathbb{N} \to \mathrm{Bool}$. -/
@[ext]
structure ITTM3Config (Q : Type*) where
  /-- Current control state of the $3$-tape machine. -/
  state : Q
  /-- Current shared head cell position on the three tapes. -/
  head : ℕ
  /-- Current binary contents of the input tape. -/
  inputTape : ℕ → Bool
  /-- Current binary contents of the scratch tape. -/
  scratchTape : ℕ → Bool
  /-- Current binary contents of the output tape. -/
  outputTape : ℕ → Bool

namespace ITTM3Config

/-- Default `Inhabited` instance on `ITTM3Config Q` when $Q$ is inhabited, placing the head at cell
$0$ with blank (`unaryTape 0`) input, scratch, and output tapes. -/
instance instInhabited {Q : Type*} [Inhabited Q] : Inhabited (ITTM3Config Q) :=
  ⟨⟨default, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩⟩

/-- For any inhabited state type $Q$, `ITTM3Config Q` is nontrivial since `ITTM3Config.head` can
take distinct cell positions $0$ and $1$. -/
theorem nontrivial (Q : Type*) [Inhabited Q] : Nontrivial (ITTM3Config Q) :=
  ⟨⟨⟨default, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩,
    ⟨default, 1, unaryTape 0, unaryTape 0, unaryTape 0⟩,
    fun h ↦ by nomatch congrArg ITTM3Config.head h⟩⟩

end ITTM3Config

/-- A deterministic $3$-tape Infinite-Time Turing Machine with $n$ working states, specified by an
initial control state `ITTM3.initState` and a transition table `ITTM3.trans` acting on the active
state and the three scanned bits at the shared head position. -/
@[ext]
structure ITTM3 (n : ℕ) where
  /-- Initial control state of the $3$-tape ITTM. -/
  initState : ITTMState n
  /-- Transition function mapping an active control state and the three scanned bits (input,
  scratch, output) to the next state, the three written bits, and the shared head movement
  direction. -/
  trans : ITTMActiveState n → Bool → Bool → Bool → ITTMState n × (Bool × Bool × Bool) × HeadDir

namespace ITTM3

/-- Default $3$-tape ITTM starting in `ITTMState.halt` and mapping all transitions to
`(.halt, (false, false, false), .stay)`. -/
instance instInhabited {n : ℕ} : Inhabited (ITTM3 n) :=
  ⟨⟨.halt, fun _ _ _ _ ↦ (.halt, (false, false, false), .stay)⟩⟩

/-- Equivalence between `ITTM3 n` and the product of its initial-state type and uncurried
transition table type. -/
def equivUncurry (n : ℕ) :
    ITTM3 n ≃
      ITTMState n ×
        ((ITTMActiveState n × Bool × Bool × Bool) →
          ITTMState n × (Bool × Bool × Bool) × HeadDir) where
  toFun M := (M.initState, fun ⟨q, b₁, b₂, b₃⟩ ↦ M.trans q b₁ b₂ b₃)
  invFun p := ⟨p.1, fun q b₁ b₂ b₃ ↦ p.2 (q, b₁, b₂, b₃)⟩
  left_inv M := by cases M; rfl
  right_inv p := by cases p; rfl

/-- Definitional equality for `ITTM3.equivUncurry`. -/
lemma equivUncurry_def (n : ℕ) :
    equivUncurry n =
      { toFun := fun M ↦ (M.initState, fun ⟨q, b₁, b₂, b₃⟩ ↦ M.trans q b₁ b₂ b₃)
        invFun := fun p ↦ ⟨p.1, fun q b₁ b₂ b₃ ↦ p.2 (q, b₁, b₂, b₃)⟩
        left_inv := fun M ↦ by cases M; rfl
        right_inv := fun p ↦ by cases p; rfl } := rfl

/-- `ITTM3.equivUncurry` unpacks a $3$-tape ITTM $M$ into its initial state and uncurried
transition table. -/
@[simp, grind =]
lemma equivUncurry_apply (n : ℕ) (M : ITTM3 n) :
    equivUncurry n M = (M.initState, fun ⟨q, b₁, b₂, b₃⟩ ↦ M.trans q b₁ b₂ b₃) := rfl

/-- The inverse of `ITTM3.equivUncurry` re-curries a pair into a $3$-tape ITTM. -/
@[simp, grind =]
lemma equivUncurry_symm_apply (n : ℕ)
    (p : ITTMState n ×
      ((ITTMActiveState n × Bool × Bool × Bool) →
        ITTMState n × (Bool × Bool × Bool) × HeadDir)) :
    (equivUncurry n).symm p = ⟨p.1, fun q b₁ b₂ b₃ ↦ p.2 (q, b₁, b₂, b₃)⟩ := rfl

/-- Decidable equality on `ITTM3 n` transported along `ITTM3.equivUncurry`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (ITTM3 n) :=
  @Equiv.decidableEq _ _ (equivUncurry n) (@instDecidableEqProd _ _ _ Fintype.decidablePiFintype)

/-- Finite enumeration of all $n$-work-state $3$-tape ITTMs `ITTM3 n` via `ITTM3.equivUncurry`. -/
instance instFintype {n : ℕ} : Fintype (ITTM3 n) :=
  Fintype.ofEquiv _ (equivUncurry n).symm

/-- For every $n \in \mathbb{N}$, `ITTM3 n` is nontrivial since `ITTM3.initState` can be
`ITTMState.halt` or `ITTMState.limit`. -/
theorem nontrivial (n : ℕ) : Nontrivial (ITTM3 n) :=
  ⟨⟨⟨.halt, fun _ _ _ _ ↦ (.halt, (false, false, false), .stay)⟩,
    ⟨.limit, fun _ _ _ _ ↦ (.halt, (false, false, false), .stay)⟩,
    fun h ↦ by nomatch congrArg ITTM3.initState h⟩⟩

/-- Initial $3$-tape configuration of a $3$-tape ITTM $M$ with specified initial input, scratch,
and output tapes and head at cell $0$. -/
def initConfigTapes {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    ITTM3Config (ITTMState n) :=
  ⟨M.initState, 0, inT, scrT, outT⟩

/-- Definitional equality for `ITTM3.initConfigTapes`. -/
lemma initConfigTapes_def {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    M.initConfigTapes inT scrT outT = ⟨M.initState, 0, inT, scrT, outT⟩ := rfl

/-- The control state of `M.initConfigTapes inT scrT outT` is `M.initState`. -/
@[simp, grind =]
lemma initConfigTapes_state {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    (M.initConfigTapes inT scrT outT).state = M.initState := rfl

/-- The shared head position of `M.initConfigTapes inT scrT outT` is $0$. -/
@[simp, grind =]
lemma initConfigTapes_head {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    (M.initConfigTapes inT scrT outT).head = 0 := rfl

/-- The input tape of `M.initConfigTapes inT scrT outT` is `inT`. -/
@[simp, grind =]
lemma initConfigTapes_inputTape {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    (M.initConfigTapes inT scrT outT).inputTape = inT := rfl

/-- The scratch tape of `M.initConfigTapes inT scrT outT` is `scrT`. -/
@[simp, grind =]
lemma initConfigTapes_scratchTape {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    (M.initConfigTapes inT scrT outT).scratchTape = scrT := rfl

/-- The output tape of `M.initConfigTapes inT scrT outT` is `outT`. -/
@[simp, grind =]
lemma initConfigTapes_outputTape {n : ℕ} (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    (M.initConfigTapes inT scrT outT).outputTape = outT := rfl

/-- Standard initial $3$-tape configuration of a $3$-tape ITTM $M$ on `input`, with blank
(`unaryTape 0`) initial scratch and output tapes and head at cell $0$. -/
def initConfig {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) : ITTM3Config (ITTMState n) :=
  M.initConfigTapes input (unaryTape 0) (unaryTape 0)

/-- Definitional equality for `ITTM3.initConfig`. -/
lemma initConfig_def {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) :
    M.initConfig input = M.initConfigTapes input (unaryTape 0) (unaryTape 0) := rfl

/-- The control state of `M.initConfig input` is `M.initState`. -/
@[simp, grind =]
lemma initConfig_state {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) :
    (M.initConfig input).state = M.initState := rfl

/-- The shared head position of `M.initConfig input` is $0$. -/
@[simp, grind =]
lemma initConfig_head {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) :
    (M.initConfig input).head = 0 := rfl

/-- The input tape of `M.initConfig input` is `input`. -/
@[simp, grind =]
lemma initConfig_inputTape {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) :
    (M.initConfig input).inputTape = input := rfl

/-- The scratch tape of `M.initConfig input` is the blank tape `unaryTape 0`. -/
@[simp, grind =]
lemma initConfig_scratchTape {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) :
    (M.initConfig input).scratchTape = unaryTape 0 := rfl

/-- The output tape of `M.initConfig input` is the blank tape `unaryTape 0`. -/
@[simp, grind =]
lemma initConfig_outputTape {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool) :
    (M.initConfig input).outputTape = unaryTape 0 := rfl

/-- Single-step transition of a $3$-tape ITTM $M$ on a $3$-tape configuration $c$. Halting
configurations remain fixed; limit and working configurations apply `M.trans` to the three scanned
bits at `c.head`, update all three tapes at `c.head`, and move the shared head. -/
def step {n : ℕ} (M : ITTM3 n) (c : ITTM3Config (ITTMState n)) : ITTM3Config (ITTMState n) :=
  match c.state with
  | .halt => c
  | .limit =>
    let res := M.trans .limit (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
    ⟨res.1, res.2.2.move c.head, Function.update c.inputTape c.head res.2.1.1,
      Function.update c.scratchTape c.head res.2.1.2.1,
      Function.update c.outputTape c.head res.2.1.2.2⟩
  | .work i =>
    let res := M.trans (.work i) (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
    ⟨res.1, res.2.2.move c.head, Function.update c.inputTape c.head res.2.1.1,
      Function.update c.scratchTape c.head res.2.1.2.1,
      Function.update c.outputTape c.head res.2.1.2.2⟩

/-- Definitional equality for `ITTM3.step`. -/
lemma step_def {n : ℕ} (M : ITTM3 n) (c : ITTM3Config (ITTMState n)) :
    M.step c =
      match c.state with
      | .halt => c
      | .limit =>
        let res := M.trans .limit (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
        ⟨res.1, res.2.2.move c.head, Function.update c.inputTape c.head res.2.1.1,
          Function.update c.scratchTape c.head res.2.1.2.1,
          Function.update c.outputTape c.head res.2.1.2.2⟩
      | .work i =>
        let res :=
          M.trans (.work i) (c.inputTape c.head) (c.scratchTape c.head) (c.outputTape c.head)
        ⟨res.1, res.2.2.move c.head, Function.update c.inputTape c.head res.2.1.1,
          Function.update c.scratchTape c.head res.2.1.2.1,
          Function.update c.outputTape c.head res.2.1.2.2⟩ := rfl

/-- `ITTM3.step` fixes any configuration in `ITTMState.halt`. -/
@[simp, grind =]
lemma step_halt {n : ℕ} (M : ITTM3 n) (h : ℕ) (inT scrT outT : ℕ → Bool) :
    M.step ⟨.halt, h, inT, scrT, outT⟩ = ⟨.halt, h, inT, scrT, outT⟩ := rfl

/-- `ITTM3.step` fixes any configuration `c` whose control state is `ITTMState.halt`. -/
@[simp]
lemma step_of_state_eq_halt {n : ℕ} (M : ITTM3 n) {c : ITTM3Config (ITTMState n)}
    (hc : c.state = .halt) : M.step c = c := by
  rcases c with ⟨q, h, inT, scrT, outT⟩
  dsimp at hc
  subst hc
  rfl

/-- Explicit single-step update of a $3$-tape ITTM $M$ in `ITTMState.limit`. -/
@[simp, grind =]
lemma step_limit {n : ℕ} (M : ITTM3 n) (h : ℕ) (inT scrT outT : ℕ → Bool) :
    M.step ⟨.limit, h, inT, scrT, outT⟩ =
      ⟨(M.trans .limit (inT h) (scrT h) (outT h)).1,
        (M.trans .limit (inT h) (scrT h) (outT h)).2.2.move h,
        Function.update inT h (M.trans .limit (inT h) (scrT h) (outT h)).2.1.1,
        Function.update scrT h (M.trans .limit (inT h) (scrT h) (outT h)).2.1.2.1,
        Function.update outT h (M.trans .limit (inT h) (scrT h) (outT h)).2.1.2.2⟩ := rfl

/-- Explicit single-step update of a $3$-tape ITTM $M$ in working state `ITTMState.work i`. -/
@[simp, grind =]
lemma step_work {n : ℕ} (M : ITTM3 n) (i : Fin n) (h : ℕ) (inT scrT outT : ℕ → Bool) :
    M.step ⟨.work i, h, inT, scrT, outT⟩ =
      ⟨(M.trans (.work i) (inT h) (scrT h) (outT h)).1,
        (M.trans (.work i) (inT h) (scrT h) (outT h)).2.2.move h,
        Function.update inT h (M.trans (.work i) (inT h) (scrT h) (outT h)).2.1.1,
        Function.update scrT h (M.trans (.work i) (inT h) (scrT h) (outT h)).2.1.2.1,
        Function.update outT h (M.trans (.work i) (inT h) (scrT h) (outT h)).2.1.2.2⟩ := rfl

/-- Explicit single-step update of a $3$-tape ITTM $M$ in any active control state `q.toState`. -/
@[simp, grind =]
lemma step_active {n : ℕ} (M : ITTM3 n) (q : ITTMActiveState n) (h : ℕ)
    (inT scrT outT : ℕ → Bool) :
    M.step ⟨q.toState, h, inT, scrT, outT⟩ =
      ⟨(M.trans q (inT h) (scrT h) (outT h)).1,
        (M.trans q (inT h) (scrT h) (outT h)).2.2.move h,
        Function.update inT h (M.trans q (inT h) (scrT h) (outT h)).2.1.1,
        Function.update scrT h (M.trans q (inT h) (scrT h) (outT h)).2.1.2.1,
        Function.update outT h (M.trans q (inT h) (scrT h) (outT h)).2.1.2.2⟩ := by
  cases q <;> rfl

/-- A single transition of a $3$-tape ITTM $M$ increases the shared head cell position by at most
$1$. -/
theorem step_head_le {n : ℕ} (M : ITTM3 n) (c : ITTM3Config (ITTMState n)) :
    (M.step c).head ≤ c.head + 1 := by
  rcases c with ⟨_ | _ | _, h, inT, scrT, outT⟩
  · exact Nat.le_add_right h 1
  · exact HeadDir.move_le_succ _ h
  · exact HeadDir.move_le_succ _ h

/-- A single transition of a $3$-tape ITTM $M$ leaves every input-tape cell distinct from
`ITTM3Config.head` unchanged. -/
theorem step_inputTape_eq_of_ne_head {n : ℕ} (M : ITTM3 n) (c : ITTM3Config (ITTMState n))
    {j : ℕ} (hj : j ≠ c.head) :
    (M.step c).inputTape j = c.inputTape j := by
  rcases c with ⟨_ | _ | _, h, inT, scrT, outT⟩
  · rfl
  · exact Function.update_of_ne hj _ _
  · exact Function.update_of_ne hj _ _

/-- A single transition of a $3$-tape ITTM $M$ leaves every scratch-tape cell distinct from
`ITTM3Config.head` unchanged. -/
theorem step_scratchTape_eq_of_ne_head {n : ℕ} (M : ITTM3 n) (c : ITTM3Config (ITTMState n))
    {j : ℕ} (hj : j ≠ c.head) :
    (M.step c).scratchTape j = c.scratchTape j := by
  rcases c with ⟨_ | _ | _, h, inT, scrT, outT⟩
  · rfl
  · exact Function.update_of_ne hj _ _
  · exact Function.update_of_ne hj _ _

/-- A single transition of a $3$-tape ITTM $M$ leaves every output-tape cell distinct from
`ITTM3Config.head` unchanged. -/
theorem step_outputTape_eq_of_ne_head {n : ℕ} (M : ITTM3 n) (c : ITTM3Config (ITTMState n))
    {j : ℕ} (hj : j ≠ c.head) :
    (M.step c).outputTape j = c.outputTape j := by
  rcases c with ⟨_ | _ | _, h, inT, scrT, outT⟩
  · rfl
  · exact Function.update_of_ne hj _ _
  · exact Function.update_of_ne hj _ _

end ITTM3

end ThreeTapeMachines

section OneTapeToThreeTapeEmbedding

namespace ITTM1

/-- Canonical embedding of an $n$-work-state $1$-tape ITTM $M$ into `ITTM3 n`, executing `M.trans`
on the input tape while echoing the scanned scratch and output bits unchanged. -/
def toITTM3 {n : ℕ} (M : ITTM1 n) : ITTM3 n where
  initState := M.initState
  trans := fun q b₁ b₂ b₃ ↦
    let res := M.trans q b₁
    (res.1, (res.2.1, b₂, b₃), res.2.2)

/-- Definitional equality for `ITTM1.toITTM3`. -/
lemma toITTM3_def {n : ℕ} (M : ITTM1 n) :
    M.toITTM3 =
      { initState := M.initState
        trans := fun q b₁ b₂ b₃ ↦
          let res := M.trans q b₁
          (res.1, (res.2.1, b₂, b₃), res.2.2) } := rfl

/-- The initial state of `M.toITTM3` is `M.initState`. -/
@[simp, grind =]
lemma toITTM3_initState {n : ℕ} (M : ITTM1 n) :
    M.toITTM3.initState = M.initState := rfl

/-- The transition table of `M.toITTM3` applies `M.trans q b₁` to the input tape and echoes the
scanned scratch bit `b₂` and output bit `b₃`. -/
@[simp, grind =]
lemma toITTM3_trans {n : ℕ} (M : ITTM1 n) (q : ITTMActiveState n) (b₁ b₂ b₃ : Bool) :
    M.toITTM3.trans q b₁ b₂ b₃ =
      ((M.trans q b₁).1, ((M.trans q b₁).2.1, b₂, b₃), (M.trans q b₁).2.2) := rfl

/-- The canonical embedding `ITTM1.toITTM3` from $1$-tape ITTMs into $3$-tape ITTMs is
injective. -/
theorem toITTM3_injective (n : ℕ) : Function.Injective (@ITTM1.toITTM3 n) := by
  intro M₁ M₂ hM
  ext : 1
  · exact congrArg ITTM3.initState hM
  · funext q b₁
    have ht : M₁.toITTM3.trans q b₁ false false = M₂.toITTM3.trans q b₁ false false :=
      congrFun (congrFun (congrFun (congrFun (congrArg ITTM3.trans hM) q) b₁) false) false
    simp only [toITTM3_trans, Prod.mk.injEq] at ht
    exact Prod.ext ht.1 (Prod.ext ht.2.1.1 ht.2.2)

/-- Two $1$-tape ITTMs have equal images under `ITTM1.toITTM3` if and only if they are equal. -/
@[simp, grind =]
lemma toITTM3_inj {n : ℕ} {M₁ M₂ : ITTM1 n} :
    M₁.toITTM3 = M₂.toITTM3 ↔ M₁ = M₂ :=
  (toITTM3_injective n).eq_iff

/-- Single-step commutation between `ITTM1.step` and `ITTM3.step` along `ITTM1.toITTM3`, leaving
arbitrary scratch and output tapes unchanged. -/
@[simp, grind =]
theorem step_toITTM3 {n : ℕ} (M : ITTM1 n) (c : OneTapeTMConfig (ITTMState n))
    (scrT outT : ℕ → Bool) :
    M.toITTM3.step ⟨c.state, c.head, c.tape, scrT, outT⟩ =
      ⟨(M.step c).state, (M.step c).head, (M.step c).tape, scrT, outT⟩ := by
  rcases c with ⟨_ | _ | i, h, T⟩
  · rfl
  all_goals
    ext : 1
    · rfl
    · rfl
    · rfl
    · exact Function.update_eq_self h scrT
    · exact Function.update_eq_self h outT

end ITTM1

end OneTapeToThreeTapeEmbedding
