module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval

import Mathlib.Data.Fintype.BigOperators

/-!
# Two-Way Binary Turing Machines

Classical deterministic two-way infinite-tape binary Turing machines on `Turing.Tape Bool` and
`Turing.Dir`.

## Main declarations

- `Turing.TwoWayTMConfig`, `Turing.TwoWayTMConfig.iterate_tape_nth_eq_false_of_lt`: two-way tape
  configurations over control state type $Q$ and finite-propagation tape locality.
- `Turing.TwoWayBinaryTM`, `Turing.TwoWayBinaryTM.equivFun`, `Turing.TwoWayBinaryTM.card`:
  $n$-work-state two-way binary Turing machines of cardinality $(4(n + 1))^{2n}$.
- `Turing.TwoWayBinaryTM.step`, `Turing.TwoWayBinaryTM.initConfig`,
  `Turing.TwoWayBinaryTM.evalSteps`, `Turing.TwoWayBinaryTM.evalSteps_tape_nth_eq_false_of_lt`:
  blank-tape transition semantics and spatial support bound $|i| \le k$.
- `Turing.TwoWayBinaryTM.HaltsInStepsOnBlank`, `Turing.TwoWayBinaryTM.HaltsOnBlank`,
  `Turing.TwoWayBinaryTM.time`, `Turing.TwoWayBinaryTM.score`, `Turing.TwoWayBinaryTM.castLE`:
  halting predicates, halting time $\tau(M)$, ones-count score $\sigma(M) \le \tau(M)$, and
  state padding for $0 < m \le n$.
- `Turing.haltZeroTwoWayTM`, `Turing.writeOneHaltTwoWayTM`, `Turing.loopRightTwoWayTM`,
  `Turing.writeOneRightTwoWayTM`, `Turing.exists_haltsOnBlank`,
  `Turing.exists_not_haltsOnBlank_of_one_le`, `Turing.TwoWayBinaryTM.SimulatesProcess`,
  `Turing.not_haltsOnBlank_of_simulatesProcess`, `Turing.writeOneRightTwoWayTM_simulatesProcess`,
  `Turing.writeOneHaltTwoWayTM_simulatesProcess`:
  witness machines, nontrivial separation, and non-halting by process simulation.
-/

public section

namespace Turing

private lemma default_tape_nth (j : ℤ) : (default : Turing.Tape Bool).nth j = false := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (Turing.ListBlank.mk ([] : List Bool)).nth n = false
      simp [Turing.ListBlank.nth_mk]
  | negSucc n =>
    change (Turing.ListBlank.mk ([] : List Bool)).nth n = false
    simp [Turing.ListBlank.nth_mk]

private lemma default_tape_write_false_move_right :
    ((default : Turing.Tape Bool).write false).move .right = default := by
  change (⟨(Turing.ListBlank.mk ([] : List Bool)).head,
    (Turing.ListBlank.mk ([] : List Bool)).cons false,
    (Turing.ListBlank.mk ([] : List Bool)).tail⟩ : Turing.Tape Bool) =
    ⟨false, Turing.ListBlank.mk [], Turing.ListBlank.mk []⟩
  congr 1
  ext i
  cases i <;> simp [Turing.ListBlank.nth_mk]

section TwoWayTMConfig

/-- Two-way binary Turing machine configuration over state type $Q$, consisting of an optional
working state (`none` denoting halt) and a doubly infinite binary tape `Turing.Tape Bool`. -/
@[ext]
structure TwoWayTMConfig (Q : Type*) where
  /-- Current control state (`none` when halted, `some q` when working). -/
  state : Option Q
  /-- Doubly infinite binary tape centered at the read/write head at cell $0$. -/
  tape : Turing.Tape Bool

namespace TwoWayTMConfig

/-- Default halted configuration on the blank tape. -/
instance instInhabited {Q : Type*} : Inhabited (TwoWayTMConfig Q) :=
  ⟨⟨none, default⟩⟩

/-- Canonical `Nontrivial` instance on `TwoWayTMConfig Q` whenever $Q$ is nonempty. -/
instance instNontrivial {Q : Type*} [Nonempty Q] : Nontrivial (TwoWayTMConfig Q) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  exact ⟨⟨⟨none, default⟩, ⟨some q, default⟩,
    fun h ↦ by nomatch congrArg TwoWayTMConfig.state h⟩⟩

/-- Finite-step locality for two-way configuration step operators: if every step preserves the
tape or writes at cell $0$ and shifts by one cell, and `c.tape` is `false` for $|j| > r$, then
after $k$ steps every cell $|i| > r + k$ remains `false`. -/
theorem iterate_tape_nth_eq_false_of_lt {Q : Type*}
    (step : TwoWayTMConfig Q → TwoWayTMConfig Q)
    (htape : ∀ c, (step c).tape = c.tape ∨ ∃ b' d, (step c).tape = (c.tape.write b').move d)
    (k r : ℕ) (c : TwoWayTMConfig Q)
    (hc : ∀ j : ℤ, r < j.natAbs → c.tape.nth j = false)
    {i : ℤ} (hi : r + k < i.natAbs) :
    ((step^[k]) c).tape.nth i = false := by
  induction k generalizing r c with
  | zero => exact hc i (by simpa using hi)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih (r + 1) (step c) (fun j hj ↦ ?_) (by omega)
    rcases htape c with hsame | ⟨b', d, hmove⟩
    · rw [hsame]
      exact hc j (by omega)
    · rw [hmove]
      cases d with
      | left =>
        rw [Turing.Tape.move_left_nth, Turing.Tape.write_nth]
        have hne : j - 1 ≠ 0 := by omega
        have hnat : r < (j - 1).natAbs := by omega
        simp [hne, hc (j - 1) hnat]
      | right =>
        rw [Turing.Tape.move_right_nth, Turing.Tape.write_nth]
        have hne : j + 1 ≠ 0 := by omega
        have hnat : r < (j + 1).natAbs := by omega
        simp [hne, hc (j + 1) hnat]

end TwoWayTMConfig

end TwoWayTMConfig

section TwoWayBinaryTM

private def dirEquivBool : Turing.Dir ≃ Bool where
  toFun | .left => false | .right => true
  invFun | false => .left | true => .right
  left_inv d := by cases d <;> rfl
  right_inv b := by cases b <;> rfl

/-- An $n$-work-state deterministic two-way binary Turing machine on `Turing.Tape Bool`. -/
@[ext]
structure TwoWayBinaryTM (n : ℕ) where
  /-- Transition function mapping working state $i$ and scanned bit $b$ to `(q', b', d)`. -/
  trans : Fin n → Bool → Option (Fin n) × Bool × Turing.Dir
  deriving DecidableEq

namespace TwoWayBinaryTM

/-- Default $n$-work-state two-way machine halting immediately on every transition. -/
instance instInhabited {n : ℕ} : Inhabited (TwoWayBinaryTM n) :=
  ⟨⟨fun _ _ ↦ (none, false, .right)⟩⟩

/-- Equivalence between `TwoWayBinaryTM n` and boolean-encoded transition tables
`Fin n → Bool → Option (Fin n) × Bool × Bool`, encoding `.left` as `false` and `.right` as
`true`. -/
def equivFun (n : ℕ) : TwoWayBinaryTM n ≃ (Fin n → Bool → Option (Fin n) × Bool × Bool) where
  toFun M i b := ((M.trans i b).1, (M.trans i b).2.1, dirEquivBool (M.trans i b).2.2)
  invFun f := ⟨fun i b ↦ ((f i b).1, (f i b).2.1, dirEquivBool.symm (f i b).2.2)⟩
  left_inv M := by
    apply TwoWayBinaryTM.ext; funext i b
    rcases h : M.trans i b with ⟨q, bw, d⟩; cases d <;> simp [dirEquivBool, h]
  right_inv f := by
    funext i b; rcases h : f i b with ⟨q, bw, d⟩; cases d <;> simp [dirEquivBool, h]

/-- Definitional equality for `TwoWayBinaryTM.equivFun`. -/
lemma equivFun_def (n : ℕ) :
    equivFun n =
      { toFun := fun M i b ↦ ((M.trans i b).1, (M.trans i b).2.1,
          match (M.trans i b).2.2 with | .left => false | .right => true)
        invFun := fun f ↦ ⟨fun i b ↦ ((f i b).1, (f i b).2.1,
          match (f i b).2.2 with | false => .left | true => .right)⟩
        left_inv := fun M ↦ by
          apply TwoWayBinaryTM.ext; funext i b
          rcases h : M.trans i b with ⟨q, bw, d⟩; cases d <;> simp [h]
        right_inv := fun f ↦ by
          funext i b; rcases h : f i b with ⟨q, bw, d⟩; cases d <;> simp [h] } := (rfl)

/-- Applying `TwoWayBinaryTM.equivFun n` encodes `.left` as `false` and `.right` as `true`. -/
@[simp, grind =]
lemma equivFun_apply (n : ℕ) (M : TwoWayBinaryTM n) (i : Fin n) (b : Bool) :
    equivFun n M i b = ((M.trans i b).1, (M.trans i b).2.1,
      match (M.trans i b).2.2 with | .left => false | .right => true) := (rfl)

/-- Applying `(TwoWayBinaryTM.equivFun n).symm` decodes `false` as `.left` and `true` as
`.right`. -/
@[simp, grind =]
lemma equivFun_symm_apply (n : ℕ) (f : Fin n → Bool → Option (Fin n) × Bool × Bool)
    (i : Fin n) (b : Bool) :
    ((equivFun n).symm f).trans i b = ((f i b).1, (f i b).2.1,
      match (f i b).2.2 with | false => .left | true => .right) := (rfl)

/-- Finite enumeration of `TwoWayBinaryTM n` transported along `TwoWayBinaryTM.equivFun`. -/
instance instFintype {n : ℕ} : Fintype (TwoWayBinaryTM n) :=
  Fintype.ofEquiv _ (equivFun n).symm

/-- The finite type `TwoWayBinaryTM n` has cardinality $(4(n + 1))^{2n}$. -/
@[simp]
theorem card (n : ℕ) : Fintype.card (TwoWayBinaryTM n) = (4 * (n + 1)) ^ (2 * n) := by
  rw [Fintype.card_congr (equivFun n), Fintype.card_fun, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul]
  have h : (n + 1) * (2 * 2) = 4 * (n + 1) := by omega
  rw [h]

/-- For $n > 0$, `TwoWayBinaryTM n` is nontrivial. -/
theorem nontrivial_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (TwoWayBinaryTM n) :=
  ⟨⟨⟨fun _ _ ↦ (none, false, .right)⟩, ⟨fun _ _ ↦ (none, true, .right)⟩, fun h ↦ by
    have hfalse := congrArg (fun M : TwoWayBinaryTM n ↦ (M.trans ⟨0, hn⟩ false).2.1) h
    nomatch hfalse⟩⟩

/-- Canonical `Nontrivial` instance on `TwoWayBinaryTM n` whenever `[NeZero n]`. -/
instance instNontrivial {n : ℕ} [NeZero n] : Nontrivial (TwoWayBinaryTM n) :=
  nontrivial_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))

section Execution

variable {m n : ℕ}

/-- Single-step transition of `M` on `c`: halted configurations stay fixed; in state `some i`,
`M` applies `M.trans i c.tape.head`, writes the output bit, and moves the tape. -/
def step (M : TwoWayBinaryTM n) (c : TwoWayTMConfig (Fin n)) : TwoWayTMConfig (Fin n) :=
  match c.state with
  | none => c
  | some i =>
    let (q', b', d) := M.trans i c.tape.head
    ⟨q', (c.tape.write b').move d⟩

/-- Definitional equality for `TwoWayBinaryTM.step`. -/
lemma step_def (M : TwoWayBinaryTM n) (c : TwoWayTMConfig (Fin n)) :
    M.step c =
      match c.state with
      | none => c
      | some i =>
        let (q', b', d) := M.trans i c.tape.head
        ⟨q', (c.tape.write b').move d⟩ := (rfl)

/-- Single-step execution fixes `⟨none, T⟩`. -/
@[simp, grind =]
lemma step_none (M : TwoWayBinaryTM n) (T : Turing.Tape Bool) :
    M.step ⟨none, T⟩ = ⟨none, T⟩ := (rfl)

/-- Single-step execution fixes any configuration with `c.state = none`. -/
lemma step_of_state_eq_none (M : TwoWayBinaryTM n) {c : TwoWayTMConfig (Fin n)}
    (hc : c.state = none) : M.step c = c := by
  cases c with | mk state tape => dsimp at hc; subst hc; rfl

/-- Single-step execution on `⟨some i, T⟩` applies `M.trans i T.head`. -/
@[simp, grind =]
lemma step_some (M : TwoWayBinaryTM n) (i : Fin n) (T : Turing.Tape Bool) :
    M.step ⟨some i, T⟩ =
      ⟨(M.trans i T.head).1, (T.write (M.trans i T.head).2.1).move (M.trans i T.head).2.2⟩ :=
  (rfl)

/-- Initial blank-tape configuration: state `some 0` on `default` when $0 < n$, and `none` when
$n = 0$. -/
def initConfig (n : ℕ) : TwoWayTMConfig (Fin n) :=
  ⟨if h : 0 < n then some ⟨0, h⟩ else none, default⟩

/-- Definitional equality for `TwoWayBinaryTM.initConfig`. -/
lemma initConfig_def (n : ℕ) :
    initConfig n = ⟨if h : 0 < n then some ⟨0, h⟩ else none, default⟩ := (rfl)

/-- Initial control state of `initConfig n`. -/
@[simp, grind =]
lemma initConfig_state (n : ℕ) :
    (initConfig n).state = if h : 0 < n then some ⟨0, h⟩ else none := (rfl)

/-- Initial tape of `initConfig n` is the blank two-way tape `default`. -/
@[simp, grind =]
lemma initConfig_tape (n : ℕ) : (initConfig n).tape = default := (rfl)

/-- Configuration of `M` after $k \in \mathbb{N}$ transitions starting from `initConfig n`. -/
def evalSteps (M : TwoWayBinaryTM n) : ℕ → TwoWayTMConfig (Fin n)
  | 0 => initConfig n
  | k + 1 => M.step (M.evalSteps k)

/-- Zero-step evaluation `M.evalSteps 0` is `initConfig n`. -/
@[simp, grind =]
lemma evalSteps_zero (M : TwoWayBinaryTM n) : M.evalSteps 0 = initConfig n := (rfl)

/-- Evaluating $k + 1$ steps applies `M.step` to `M.evalSteps k`. -/
@[simp, grind =]
lemma evalSteps_succ (M : TwoWayBinaryTM n) (k : ℕ) :
    M.evalSteps (k + 1) = M.step (M.evalSteps k) := (rfl)

/-- `M.evalSteps k` coincides with the $k$-fold iterate `(M.step^[k]) (initConfig n)`. -/
theorem evalSteps_eq_iterate (M : TwoWayBinaryTM n) (k : ℕ) :
    M.evalSteps k = (M.step^[k]) (initConfig n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evalSteps_succ, ih, Function.iterate_succ_apply']

/-- Evaluating $k_1 + k_2$ steps applies $k_2$ iterates of `M.step` to `M.evalSteps k₁`. -/
theorem evalSteps_add (M : TwoWayBinaryTM n) (k₁ k₂ : ℕ) :
    M.evalSteps (k₁ + k₂) = (M.step^[k₂]) (M.evalSteps k₁) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih => rw [Nat.add_succ, evalSteps_succ, ih, Function.iterate_succ_apply']

/-- Halting persistence: once `(M.evalSteps k).state = none`, configurations stay fixed for all
$k' \ge k$. -/
theorem evalSteps_eq_of_state_eq_none (M : TwoWayBinaryTM n) {k k' : ℕ}
    (hhalt : (M.evalSteps k).state = none) (hle : k ≤ k') :
    M.evalSteps k' = M.evalSteps k := by
  induction k', hle using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [evalSteps_succ, ih, step_of_state_eq_none M hhalt]

/-- After $k$ steps on the blank tape, every cell with $|i| > k$ holds `false`. -/
theorem evalSteps_tape_nth_eq_false_of_lt (M : TwoWayBinaryTM n) (k : ℕ) {i : ℤ}
    (hi : k < i.natAbs) : (M.evalSteps k).tape.nth i = false := by
  rw [evalSteps_eq_iterate]
  refine TwoWayTMConfig.iterate_tape_nth_eq_false_of_lt M.step (fun c ↦ ?_) k 0 (initConfig n)
    (fun j _ ↦ default_tape_nth j) (by simpa using hi)
  rcases c with ⟨q, T⟩
  cases q with
  | none => exact Or.inl rfl
  | some q => exact Or.inr ⟨(M.trans q T.head).2.1, (M.trans q T.head).2.2, rfl⟩

/-- Predicate asserting that `M` is in state `none` after $k$ steps on the blank tape. -/
def HaltsInStepsOnBlank (M : TwoWayBinaryTM n) (k : ℕ) : Prop :=
  (M.evalSteps k).state = none

/-- Definitional equality for `TwoWayBinaryTM.HaltsInStepsOnBlank`. -/
lemma haltsInStepsOnBlank_def (M : TwoWayBinaryTM n) (k : ℕ) :
    M.HaltsInStepsOnBlank k = ((M.evalSteps k).state = none) := (rfl)

/-- Unfolding equivalence for `TwoWayBinaryTM.HaltsInStepsOnBlank`. -/
@[grind =]
lemma haltsInStepsOnBlank_iff (M : TwoWayBinaryTM n) (k : ℕ) :
    M.HaltsInStepsOnBlank k ↔ (M.evalSteps k).state = none := Iff.rfl

/-- Decidability of whether `M` is halted after $k$ steps on the blank tape. -/
instance instDecidableHaltsInStepsOnBlank (M : TwoWayBinaryTM n) (k : ℕ) :
    Decidable (M.HaltsInStepsOnBlank k) :=
  decidable_of_iff ((M.evalSteps k).state = none) (M.haltsInStepsOnBlank_iff k).symm

/-- Monotonicity of halting in steps: if `M` halts by step $k$, it stays halted for $k' \ge k$. -/
theorem HaltsInStepsOnBlank.mono {M : TwoWayBinaryTM n} {k k' : ℕ}
    (hk : M.HaltsInStepsOnBlank k) (hle : k ≤ k') : M.HaltsInStepsOnBlank k' := by
  rw [haltsInStepsOnBlank_iff] at hk ⊢
  rw [M.evalSteps_eq_of_state_eq_none hk hle]
  exact hk

/-- Predicate asserting that `M` eventually halts on the blank tape. -/
def HaltsOnBlank (M : TwoWayBinaryTM n) : Prop :=
  ∃ k : ℕ, M.HaltsInStepsOnBlank k

/-- Definitional equality for `TwoWayBinaryTM.HaltsOnBlank`. -/
lemma haltsOnBlank_def (M : TwoWayBinaryTM n) :
    M.HaltsOnBlank = (∃ k : ℕ, M.HaltsInStepsOnBlank k) := (rfl)

/-- Unfolding equivalence for `TwoWayBinaryTM.HaltsOnBlank`. -/
lemma haltsOnBlank_iff (M : TwoWayBinaryTM n) :
    M.HaltsOnBlank ↔ ∃ k : ℕ, M.HaltsInStepsOnBlank k := Iff.rfl

/-- Blank halting time $\tau(M) \in \mathbb{N}$: the least halting step when `M.HaltsOnBlank`
holds, and $0$ otherwise. -/
noncomputable def time (M : TwoWayBinaryTM n) : ℕ := by
  classical exact if h : M.HaltsOnBlank then Nat.find (M.haltsOnBlank_iff.mp h) else 0

/-- Definitional equality for `TwoWayBinaryTM.time`. -/
lemma time_def (M : TwoWayBinaryTM n) :
    M.time = (by
      classical exact if h : M.HaltsOnBlank then Nat.find (M.haltsOnBlank_iff.mp h) else 0) :=
  (rfl)

/-- When `M` halts on the blank tape, `M.time` equals `Nat.find (M.haltsOnBlank_iff.mp h)`. -/
lemma time_of_haltsOnBlank {M : TwoWayBinaryTM n} (h : M.HaltsOnBlank) :
    M.time = Nat.find (M.haltsOnBlank_iff.mp h) := by
  classical rw [time_def, dite_eq_left h]

/-- When `M` does not halt on the blank tape, `M.time` defaults to $0$. -/
lemma time_of_not_haltsOnBlank {M : TwoWayBinaryTM n} (h : ¬ M.HaltsOnBlank) :
    M.time = 0 := by
  classical rw [time_def, dite_eq_right h]

/-- When `M` halts on the blank tape, `M` is halted at step `M.time`. -/
theorem haltsInStepsOnBlank_time {M : TwoWayBinaryTM n} (h : M.HaltsOnBlank) :
    M.HaltsInStepsOnBlank M.time := by
  rw [time_of_haltsOnBlank h]
  exact Nat.find_spec (M.haltsOnBlank_iff.mp h)

/-- Any halting step count $k$ upper-bounds `M.time`. -/
theorem time_le_of_haltsInStepsOnBlank {M : TwoWayBinaryTM n} {k : ℕ}
    (hk : M.HaltsInStepsOnBlank k) : M.time ≤ k := by
  have h : M.HaltsOnBlank := ⟨k, hk⟩
  rw [time_of_haltsOnBlank h]
  exact Nat.find_min' (M.haltsOnBlank_iff.mp h) hk

/-- Uniqueness of the first halting step: if `M` halts at $k$ and not at any $j < k$, then
`M.time = k`. -/
theorem time_eq_of_first_halt {M : TwoWayBinaryTM n} {k : ℕ}
    (hk : M.HaltsInStepsOnBlank k) (hmin : ∀ j < k, ¬ M.HaltsInStepsOnBlank j) :
    M.time = k := by
  apply le_antisymm (M.time_le_of_haltsInStepsOnBlank hk)
  by_contra! hlt
  exact hmin M.time hlt (M.haltsInStepsOnBlank_time ⟨k, hk⟩)

/-- Ones-count halting score $\sigma(M) \in \mathbb{N}$ on the blank tape, counting `true` cells
in $[-M.\mathrm{time}, M.\mathrm{time}] \subseteq \mathbb{Z}$ upon halting, and $0$ otherwise. -/
noncomputable def score (M : TwoWayBinaryTM n) : ℕ := by
  classical
  exact if M.HaltsOnBlank then
    ((Finset.Icc (-(M.time : ℤ)) (M.time : ℤ)).filter
      fun i ↦ (M.evalSteps M.time).tape.nth i = true).card
  else 0

/-- Definitional equality for `TwoWayBinaryTM.score`. -/
lemma score_def (M : TwoWayBinaryTM n) :
    M.score =
      (by classical exact if M.HaltsOnBlank then
        ((Finset.Icc (-(M.time : ℤ)) (M.time : ℤ)).filter
          fun i ↦ (M.evalSteps M.time).tape.nth i = true).card
      else 0) := (rfl)

/-- Evaluation of `TwoWayBinaryTM.score` when `M` halts on the blank tape. -/
lemma score_of_haltsOnBlank {M : TwoWayBinaryTM n} (h : M.HaltsOnBlank) :
    M.score = ((Finset.Icc (-(M.time : ℤ)) (M.time : ℤ)).filter
      fun i ↦ (M.evalSteps M.time).tape.nth i = true).card := by
  classical rw [score_def, ite_eq_left h]

/-- When `M` does not halt on the blank tape, `M.score` equals $0$. -/
lemma score_of_not_haltsOnBlank {M : TwoWayBinaryTM n} (h : ¬ M.HaltsOnBlank) :
    M.score = 0 := by
  classical rw [score_def, ite_eq_right h]

/-- Every cell holding `true` on `(M.evalSteps k).tape` satisfies $|i| \le k$. -/
theorem natAbs_le_of_evalSteps_tape_nth_eq_true (M : TwoWayBinaryTM n) (k : ℕ) {i : ℤ}
    (hi : (M.evalSteps k).tape.nth i = true) : i.natAbs ≤ k := by
  by_contra! hlt
  rw [M.evalSteps_tape_nth_eq_false_of_lt k hlt] at hi
  nomatch hi

/-- Cutoff independence of `TwoWayBinaryTM.score`: for any halting `M` and any cutoff
$B \ge M.\mathrm{time}$, counting `true` cells on `Finset.Icc (-B) B` yields `M.score`. -/
theorem score_eq_card_filter_of_le {M : TwoWayBinaryTM n} (hhalt : M.HaltsOnBlank) {B : ℕ}
    (hB : M.time ≤ B) :
    M.score = ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      fun i ↦ (M.evalSteps M.time).tape.nth i = true).card := by
  rw [score_of_haltsOnBlank hhalt]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hi, ht⟩ ↦ ⟨⟨by omega, by omega⟩, ht⟩, fun ⟨_, ht⟩ ↦ ⟨?_, ht⟩⟩
  have hle := M.natAbs_le_of_evalSteps_tape_nth_eq_true M.time ht
  omega

private lemma true_filter_write_move_card_le (T : Turing.Tape Bool) (b' : Bool) (d : Turing.Dir)
    (k : ℕ) (hsupp : ∀ {j : ℤ}, T.nth j = true → j.natAbs ≤ k) :
    ((Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)).filter
      fun i ↦ ((T.write b').move d).nth i = true).card ≤
      ((Finset.Icc (-(k : ℤ)) k).filter fun i ↦ T.nth i = true).card + 1 := by
  let S : Finset ℤ := (Finset.Icc (-(k : ℤ)) k).filter fun i ↦ T.nth i = true
  let δ : ℤ := match d with | .left => 1 | .right => -1
  have hsub : ((Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)).filter
      fun i ↦ ((T.write b').move d).nth i = true) ⊆ insert δ (S.image (· + δ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, S] at hi ⊢
    by_cases hδ : i = δ
    · exact Or.inl hδ
    · right
      have ht : T.nth (i - δ) = true := by
        have h2 := hi.2
        cases d with
        | left =>
          have hne : i - 1 ≠ 0 := by dsimp [δ] at hδ; omega
          simpa [δ, Turing.Tape.move_left_nth, Turing.Tape.write_nth, hne] using h2
        | right =>
          have hne : i + 1 ≠ 0 := by dsimp [δ] at hδ; omega
          simpa [δ, sub_neg_eq_add, Turing.Tape.move_right_nth, Turing.Tape.write_nth, hne] using
            h2
      have hnat := hsupp ht
      exact ⟨i - δ, ⟨⟨by omega, by omega⟩, ht⟩, by omega⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

private lemma evalSteps_true_card_le (M : TwoWayBinaryTM n) (k : ℕ) :
    ((Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
      fun i ↦ (M.evalSteps k).tape.nth i = true).card ≤ k := by
  induction k with
  | zero =>
    have hempty : ((Finset.Icc (0 : ℤ) (0 : ℤ)).filter
        fun i ↦ (M.evalSteps 0).tape.nth i = true) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro _
      rw [evalSteps_zero, initConfig_tape, default_tape_nth]
      decide
    rw [Nat.cast_zero, neg_zero, hempty, Finset.card_empty]
  | succ k ih =>
    rcases hcfg : M.evalSteps k with ⟨st, T⟩
    have hsupp : ∀ {j : ℤ}, T.nth j = true → j.natAbs ≤ k := fun ht ↦
      M.natAbs_le_of_evalSteps_tape_nth_eq_true k (by rw [hcfg]; exact ht)
    cases st with
    | none =>
      have heq : M.evalSteps (k + 1) = ⟨none, T⟩ := by rw [evalSteps_succ, hcfg, step_none]
      have hsub : ((Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)).filter
          fun i ↦ (M.evalSteps (k + 1)).tape.nth i = true) ⊆
          ((Finset.Icc (-(k : ℤ)) k).filter fun i ↦ (M.evalSteps k).tape.nth i = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Icc, heq, hcfg] at hi ⊢
        have hnat := hsupp hi.2
        exact ⟨⟨by omega, by omega⟩, hi.2⟩
      exact (Finset.card_le_card hsub).trans (ih.trans (Nat.le_succ k))
    | some q =>
      have hstep : (M.evalSteps (k + 1)).tape =
          ((T.write (M.trans q T.head).2.1).move (M.trans q T.head).2.2) := by
        rw [evalSteps_succ, hcfg, step_some]
      simp only [hstep]
      refine (true_filter_write_move_card_le T _ _ k hsupp).trans ?_
      simpa [hcfg] using Nat.add_le_add_right ih 1

/-- Every two-way binary Turing machine $M$ satisfies $\sigma(M) \le \tau(M)$. -/
theorem score_le_time (M : TwoWayBinaryTM n) : M.score ≤ M.time := by
  by_cases hhalt : M.HaltsOnBlank
  · rw [score_of_haltsOnBlank hhalt]; exact evalSteps_true_card_le M M.time
  · rw [score_of_not_haltsOnBlank hhalt, time_of_not_haltsOnBlank hhalt]

/-- Coarse support-window upper bound $\sigma(M) \le 2\tau(M) + 1$. -/
theorem score_le_two_mul_time_add_one (M : TwoWayBinaryTM n) :
    M.score ≤ 2 * M.time + 1 :=
  M.score_le_time.trans (by omega)

/-- State-padding embedding of `TwoWayBinaryTM m` into `TwoWayBinaryTM n` for $m \le n$, mapping
active states $i < m$ via `Fin.castLE h` and padded states $i \ge m$ to `(none, false, .right)`.
-/
def castLE (h : m ≤ n) (M : TwoWayBinaryTM m) : TwoWayBinaryTM n where
  trans i b :=
    if hi : i.1 < m then
      let res := M.trans ⟨i.1, hi⟩ b
      (res.1.map (Fin.castLE h), res.2.1, res.2.2)
    else (none, false, .right)

/-- Definitional equality for `TwoWayBinaryTM.castLE`. -/
lemma castLE_def (h : m ≤ n) (M : TwoWayBinaryTM m) :
    M.castLE h =
      { trans := fun i b ↦
          if hi : i.1 < m then
            let res := M.trans ⟨i.1, hi⟩ b
            (res.1.map (Fin.castLE h), res.2.1, res.2.2)
          else (none, false, .right) } := (rfl)

/-- Transition evaluation of `M.castLE h` at an active working state `i.1 < m`. -/
@[simp, grind =]
lemma castLE_trans_of_lt (h : m ≤ n) (M : TwoWayBinaryTM m) {i : Fin n} (hi : i.1 < m)
    (b : Bool) :
    (M.castLE h).trans i b = ((M.trans ⟨i.1, hi⟩ b).1.map (Fin.castLE h),
      (M.trans ⟨i.1, hi⟩ b).2.1, (M.trans ⟨i.1, hi⟩ b).2.2) := by
  dsimp [castLE]; rw [dite_eq_left hi]

/-- Transition evaluation of `M.castLE h` at a padded state `m ≤ i.1`. -/
@[simp, grind =]
lemma castLE_trans_of_le (h : m ≤ n) (M : TwoWayBinaryTM m) {i : Fin n} (hi : m ≤ i.1)
    (b : Bool) :
    (M.castLE h).trans i b = (none, false, .right) := by
  dsimp [castLE]; rw [dite_eq_right (Nat.not_lt.mpr hi)]

/-- Reflexivity of `TwoWayBinaryTM.castLE`. -/
@[simp, grind =]
lemma castLE_rfl (h : n ≤ n) (M : TwoWayBinaryTM n) : M.castLE h = M := by
  apply TwoWayBinaryTM.ext; funext i b
  rw [castLE_trans_of_lt h M i.2 b]
  rcases hres : M.trans i b with ⟨q, bw, d⟩; cases q <;> simp

/-- Transitivity of `TwoWayBinaryTM.castLE` along $l \le m \le n$. -/
@[simp, grind =]
lemma castLE_castLE {l : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (M : TwoWayBinaryTM l) :
    (M.castLE h₁).castLE h₂ = M.castLE (h₁.trans h₂) := by
  apply TwoWayBinaryTM.ext; funext i b; dsimp [castLE]
  by_cases hi₁ : i.1 < l
  · have hi₂ : i.1 < m := lt_of_lt_of_le hi₁ h₁
    simp [hi₁, hi₂, Option.map_map]
  · by_cases hi₂ : i.1 < m <;> simp [hi₁, hi₂]

/-- State padding `TwoWayBinaryTM.castLE` is injective for every $m \le n$. -/
theorem castLE_injective (h : m ≤ n) : Function.Injective (castLE (m := m) (n := n) h) := by
  intro M₁ M₂ hM
  apply TwoWayBinaryTM.ext; funext i b
  have htr := congrFun (congrFun (congrArg TwoWayBinaryTM.trans hM) (Fin.castLE h i)) b
  simp only [castLE, Fin.val_castLE, i.2, ↓reduceDIte] at htr
  rcases h₁ : M₁.trans i b with ⟨q₁, b₁, d₁⟩
  rcases h₂ : M₂.trans i b with ⟨q₂, b₂, d₂⟩
  rw [h₁, h₂] at htr; simp only [Prod.mk.injEq] at htr
  exact Prod.ext (Option.map_injective (Fin.castLE_injective h) htr.1)
    (Prod.ext htr.2.1 htr.2.2)

/-- Equality characterization for `TwoWayBinaryTM.castLE`. -/
@[simp, grind =]
lemma castLE_inj (h : m ≤ n) {M₁ M₂ : TwoWayBinaryTM m} :
    M₁.castLE h = M₂.castLE h ↔ M₁ = M₂ := (castLE_injective h).eq_iff

/-- When $0 < m \le n$, state padding preserves the entire blank-tape trajectory step by step. -/
theorem evalSteps_castLE (hm : 0 < m) (h : m ≤ n) (M : TwoWayBinaryTM m) (k : ℕ) :
    (M.castLE h).evalSteps k =
      ⟨(M.evalSteps k).state.map (Fin.castLE h), (M.evalSteps k).tape⟩ := by
  induction k with
  | zero => simp [initConfig_def, hm, lt_of_lt_of_le hm h]
  | succ k ih =>
    rw [evalSteps_succ, ih, evalSteps_succ]
    rcases M.evalSteps k with ⟨q, T⟩
    cases q with
    | none => rfl
    | some i =>
      simp only [Option.map_some, step_some]
      rw [castLE_trans_of_lt h M i.2 T.head]
      rfl

/-- When $0 < m \le n$, state padding preserves halting in $k$ steps on the blank tape. -/
@[grind =]
theorem haltsInStepsOnBlank_castLE_iff (hm : 0 < m) (h : m ≤ n) (M : TwoWayBinaryTM m) (k : ℕ) :
    (M.castLE h).HaltsInStepsOnBlank k ↔ M.HaltsInStepsOnBlank k := by
  simp [haltsInStepsOnBlank_iff, evalSteps_castLE hm h M k]

/-- When $0 < m \le n$, state padding preserves eventual halting on the blank tape. -/
@[grind =]
theorem haltsOnBlank_castLE_iff (hm : 0 < m) (h : m ≤ n) (M : TwoWayBinaryTM m) :
    (M.castLE h).HaltsOnBlank ↔ M.HaltsOnBlank := by
  simp only [haltsOnBlank_iff, haltsInStepsOnBlank_castLE_iff hm h M]

/-- When $0 < m \le n$, state padding preserves the blank halting time `TwoWayBinaryTM.time`. -/
@[simp, grind =]
theorem time_castLE (hm : 0 < m) (h : m ≤ n) (M : TwoWayBinaryTM m) :
    (M.castLE h).time = M.time := by
  by_cases hhalt : M.HaltsOnBlank
  · have hhalt' : (M.castLE h).HaltsOnBlank := (haltsOnBlank_castLE_iff hm h M).mpr hhalt
    apply le_antisymm
    · exact (M.castLE h).time_le_of_haltsInStepsOnBlank
        ((haltsInStepsOnBlank_castLE_iff hm h M M.time).mpr (M.haltsInStepsOnBlank_time hhalt))
    · exact M.time_le_of_haltsInStepsOnBlank
        ((haltsInStepsOnBlank_castLE_iff hm h M (M.castLE h).time).mp
          ((M.castLE h).haltsInStepsOnBlank_time hhalt'))
  · have hhalt' : ¬ (M.castLE h).HaltsOnBlank := mt (haltsOnBlank_castLE_iff hm h M).mp hhalt
    rw [time_of_not_haltsOnBlank hhalt', time_of_not_haltsOnBlank hhalt]

/-- When $0 < m \le n$, state padding preserves `TwoWayBinaryTM.score`. -/
@[simp, grind =]
theorem score_castLE (hm : 0 < m) (h : m ≤ n) (M : TwoWayBinaryTM m) :
    (M.castLE h).score = M.score := by
  by_cases hhalt : M.HaltsOnBlank
  · have hhalt' : (M.castLE h).HaltsOnBlank := (haltsOnBlank_castLE_iff hm h M).mpr hhalt
    rw [score_of_haltsOnBlank hhalt', score_of_haltsOnBlank hhalt, time_castLE hm h M,
      evalSteps_castLE hm h M]
  · have hhalt' : ¬ (M.castLE h).HaltsOnBlank := mt (haltsOnBlank_castLE_iff hm h M).mp hhalt
    rw [score_of_not_haltsOnBlank hhalt', score_of_not_haltsOnBlank hhalt]

/-- Predicate asserting that `M` simulates a partial transition system `step : α → Option α` from
`s₀` via an injective configuration encoding `enc` reached at step $t_0$ that preserves halting
status `(enc s).state = none ↔ step s = none` and advances every `step s = some s'` in $d \ge 1$
steps of `M`. -/
def SimulatesProcess (M : TwoWayBinaryTM n) {α : Type*} (step : α → Option α) (s₀ : α) : Prop :=
  ∃ enc : α → TwoWayTMConfig (Fin n),
    Function.Injective enc ∧
    (∀ s, (enc s).state = none ↔ step s = none) ∧
    (∃ t₀ : ℕ, M.evalSteps t₀ = enc s₀) ∧
    (∀ s s', step s = some s' → ∃ d : ℕ, 1 ≤ d ∧ (M.step^[d]) (enc s) = enc s')

/-- Definitional equality for `TwoWayBinaryTM.SimulatesProcess`. -/
lemma simulatesProcess_def (M : TwoWayBinaryTM n) {α : Type*} (step : α → Option α) (s₀ : α) :
    M.SimulatesProcess step s₀ =
      (∃ enc : α → TwoWayTMConfig (Fin n),
        Function.Injective enc ∧
        (∀ s, (enc s).state = none ↔ step s = none) ∧
        (∃ t₀ : ℕ, M.evalSteps t₀ = enc s₀) ∧
        (∀ s s', step s = some s' → ∃ d : ℕ, 1 ≤ d ∧ (M.step^[d]) (enc s) = enc s')) := (rfl)

/-- Unfolding equivalence for `TwoWayBinaryTM.SimulatesProcess`. -/
lemma simulatesProcess_iff (M : TwoWayBinaryTM n) {α : Type*} (step : α → Option α) (s₀ : α) :
    M.SimulatesProcess step s₀ ↔
      ∃ enc : α → TwoWayTMConfig (Fin n),
        Function.Injective enc ∧
        (∀ s, (enc s).state = none ↔ step s = none) ∧
        (∃ t₀ : ℕ, M.evalSteps t₀ = enc s₀) ∧
        (∀ s s', step s = some s' → ∃ d : ℕ, 1 ≤ d ∧ (M.step^[d]) (enc s) = enc s') :=
  Iff.rfl

end Execution

end TwoWayBinaryTM

end TwoWayBinaryTM

section WitnessesAndSimulation

/-- The unique $0$-work-state two-way binary Turing machine, halting at step $0$. -/
def haltZeroTwoWayTM : TwoWayBinaryTM 0 := ⟨fun i _ ↦ Fin.elim0 i⟩

/-- Definitional equality for `haltZeroTwoWayTM`. -/
lemma haltZeroTwoWayTM_def : haltZeroTwoWayTM = ⟨fun i _ ↦ Fin.elim0 i⟩ := (rfl)

/-- Every $0$-work-state two-way binary Turing machine equals `haltZeroTwoWayTM`. -/
theorem eq_haltZeroTwoWayTM (M : TwoWayBinaryTM 0) : M = haltZeroTwoWayTM := by
  apply TwoWayBinaryTM.ext; funext i; exact Fin.elim0 i

/-- At every step $k \in \mathbb{N}$, `haltZeroTwoWayTM` stays in `⟨none, default⟩`. -/
@[simp, grind =]
theorem haltZeroTwoWayTM_evalSteps (k : ℕ) :
    haltZeroTwoWayTM.evalSteps k = ⟨none, default⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TwoWayBinaryTM.evalSteps_succ, ih, TwoWayBinaryTM.step_none]

/-- `haltZeroTwoWayTM` halts at step $0$. -/
theorem haltZeroTwoWayTM_haltsInStepsOnBlank_zero : haltZeroTwoWayTM.HaltsInStepsOnBlank 0 := by
  simp [TwoWayBinaryTM.haltsInStepsOnBlank_iff]

/-- `haltZeroTwoWayTM` halts on the blank tape. -/
theorem haltZeroTwoWayTM_haltsOnBlank : haltZeroTwoWayTM.HaltsOnBlank :=
  ⟨0, haltZeroTwoWayTM_haltsInStepsOnBlank_zero⟩

/-- Blank halting time of `haltZeroTwoWayTM` is $0$. -/
@[simp, grind =]
theorem haltZeroTwoWayTM_time : haltZeroTwoWayTM.time = 0 :=
  Nat.eq_zero_of_le_zero
    (haltZeroTwoWayTM.time_le_of_haltsInStepsOnBlank haltZeroTwoWayTM_haltsInStepsOnBlank_zero)

/-- Blank-tape ones-count score of `haltZeroTwoWayTM` is $0$. -/
@[simp, grind =]
theorem haltZeroTwoWayTM_score : haltZeroTwoWayTM.score = 0 :=
  Nat.eq_zero_of_le_zero (haltZeroTwoWayTM.score_le_time.trans_eq haltZeroTwoWayTM_time)

/-- Explicit $1$-work-state machine writing `true` at cell $0$, moving right, and halting at step
$1$ with time $1$ and score $1$. -/
def writeOneHaltTwoWayTM : TwoWayBinaryTM 1 := ⟨fun _ _ ↦ (none, true, .right)⟩

/-- Definitional equality for `writeOneHaltTwoWayTM`. -/
lemma writeOneHaltTwoWayTM_def :
    writeOneHaltTwoWayTM = ⟨fun _ _ ↦ (none, true, .right)⟩ := (rfl)

/-- Transition evaluation of `writeOneHaltTwoWayTM`. -/
@[simp, grind =]
lemma writeOneHaltTwoWayTM_trans (i : Fin 1) (b : Bool) :
    writeOneHaltTwoWayTM.trans i b = (none, true, .right) := (rfl)

/-- Initial blank-tape configuration of `writeOneHaltTwoWayTM` at step $0$. -/
theorem writeOneHaltTwoWayTM_evalSteps_zero :
    writeOneHaltTwoWayTM.evalSteps 0 = ⟨some ⟨0, Nat.zero_lt_one⟩, default⟩ := (rfl)

/-- At step $1$, `writeOneHaltTwoWayTM` halts after writing `true` and moving right. -/
theorem writeOneHaltTwoWayTM_evalSteps_one :
    writeOneHaltTwoWayTM.evalSteps 1 =
      ⟨none, ((default : Turing.Tape Bool).write true).move .right⟩ := (rfl)

/-- `writeOneHaltTwoWayTM` has not yet halted at step $0$. -/
theorem writeOneHaltTwoWayTM_not_haltsInStepsOnBlank_zero :
    ¬ writeOneHaltTwoWayTM.HaltsInStepsOnBlank 0 := by
  simp [TwoWayBinaryTM.haltsInStepsOnBlank_iff]

/-- `writeOneHaltTwoWayTM` halts in $1$ step on the blank tape. -/
theorem writeOneHaltTwoWayTM_haltsInStepsOnBlank_one :
    writeOneHaltTwoWayTM.HaltsInStepsOnBlank 1 := by
  rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, writeOneHaltTwoWayTM_evalSteps_one]

/-- `writeOneHaltTwoWayTM` halts on the blank tape. -/
theorem writeOneHaltTwoWayTM_haltsOnBlank : writeOneHaltTwoWayTM.HaltsOnBlank :=
  ⟨1, writeOneHaltTwoWayTM_haltsInStepsOnBlank_one⟩

/-- Blank halting time of `writeOneHaltTwoWayTM` is $1$. -/
@[simp, grind =]
theorem writeOneHaltTwoWayTM_time : writeOneHaltTwoWayTM.time = 1 :=
  TwoWayBinaryTM.time_eq_of_first_halt writeOneHaltTwoWayTM_haltsInStepsOnBlank_one fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact writeOneHaltTwoWayTM_not_haltsInStepsOnBlank_zero

/-- Blank-tape ones-count score of `writeOneHaltTwoWayTM` is $1$ (with `true` at index $-1$). -/
@[simp, grind =]
theorem writeOneHaltTwoWayTM_score : writeOneHaltTwoWayTM.score = 1 := by
  rw [TwoWayBinaryTM.score_of_haltsOnBlank writeOneHaltTwoWayTM_haltsOnBlank,
    writeOneHaltTwoWayTM_time, writeOneHaltTwoWayTM_evalSteps_one]
  dsimp only
  rw [Nat.cast_one]
  have hfilter : ((Finset.Icc (-(1 : ℤ)) (1 : ℤ)).filter fun i ↦
      (((default : Turing.Tape Bool).write true).move .right).nth i = true) = {-1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton,
      Turing.Tape.move_right_nth, Turing.Tape.write_nth]
    constructor
    · rintro ⟨_, ht⟩
      by_cases hi : i + 1 = 0
      · omega
      · simp [hi, default_tape_nth] at ht
    · rintro rfl; simp
  rw [hfilter, Finset.card_singleton]

/-- Explicit non-halting $1$-work-state machine staying in state $0$, writing `false`, and moving
right forever. -/
def loopRightTwoWayTM : TwoWayBinaryTM 1 :=
  ⟨fun _ _ ↦ (some ⟨0, Nat.zero_lt_one⟩, false, .right)⟩

/-- Definitional equality for `loopRightTwoWayTM`. -/
lemma loopRightTwoWayTM_def :
    loopRightTwoWayTM = ⟨fun _ _ ↦ (some ⟨0, Nat.zero_lt_one⟩, false, .right)⟩ := (rfl)

/-- Transition evaluation of `loopRightTwoWayTM`. -/
@[simp, grind =]
lemma loopRightTwoWayTM_trans (i : Fin 1) (b : Bool) :
    loopRightTwoWayTM.trans i b = (some ⟨0, Nat.zero_lt_one⟩, false, .right) := (rfl)

/-- At every step $k \in \mathbb{N}$, `loopRightTwoWayTM` remains at `⟨some 0, default⟩`. -/
@[simp, grind =]
theorem loopRightTwoWayTM_evalSteps (k : ℕ) :
    loopRightTwoWayTM.evalSteps k = ⟨some ⟨0, Nat.zero_lt_one⟩, default⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TwoWayBinaryTM.evalSteps_succ, ih, TwoWayBinaryTM.step_some, loopRightTwoWayTM_trans,
      default_tape_write_false_move_right]

/-- At every step $k \in \mathbb{N}$, `loopRightTwoWayTM` stays in working state `some 0`. -/
theorem loopRightTwoWayTM_evalSteps_state (k : ℕ) :
    (loopRightTwoWayTM.evalSteps k).state = some ⟨0, Nat.zero_lt_one⟩ := by
  rw [loopRightTwoWayTM_evalSteps]

/-- `loopRightTwoWayTM` never halts on the blank tape. -/
theorem not_haltsOnBlank_loopRightTwoWayTM : ¬ loopRightTwoWayTM.HaltsOnBlank := by
  rintro ⟨k, hk⟩
  rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, loopRightTwoWayTM_evalSteps_state] at hk
  nomatch hk

/-- Blank halting time of `loopRightTwoWayTM` is $0$. -/
@[simp, grind =]
theorem loopRightTwoWayTM_time : loopRightTwoWayTM.time = 0 :=
  loopRightTwoWayTM.time_of_not_haltsOnBlank not_haltsOnBlank_loopRightTwoWayTM

/-- Blank-tape ones-count score of `loopRightTwoWayTM` is $0$. -/
@[simp, grind =]
theorem loopRightTwoWayTM_score : loopRightTwoWayTM.score = 0 :=
  loopRightTwoWayTM.score_of_not_haltsOnBlank not_haltsOnBlank_loopRightTwoWayTM

/-- Explicit $1$-work-state machine staying in state $0$, writing `true`, and moving right forever.
-/
def writeOneRightTwoWayTM : TwoWayBinaryTM 1 :=
  ⟨fun _ _ ↦ (some ⟨0, Nat.zero_lt_one⟩, true, .right)⟩

/-- Definitional equality for `writeOneRightTwoWayTM`. -/
lemma writeOneRightTwoWayTM_def :
    writeOneRightTwoWayTM = ⟨fun _ _ ↦ (some ⟨0, Nat.zero_lt_one⟩, true, .right)⟩ := (rfl)

/-- Transition evaluation of `writeOneRightTwoWayTM`. -/
@[simp, grind =]
lemma writeOneRightTwoWayTM_trans (i : Fin 1) (b : Bool) :
    writeOneRightTwoWayTM.trans i b = (some ⟨0, Nat.zero_lt_one⟩, true, .right) := (rfl)

private theorem writeOneRightTwoWayTM_evalSteps_aux (k : ℕ) :
    (writeOneRightTwoWayTM.evalSteps k).state = some ⟨0, Nat.zero_lt_one⟩ ∧
      ∀ i : ℤ,
        (writeOneRightTwoWayTM.evalSteps k).tape.nth i = decide (-(k : ℤ) ≤ i ∧ i < 0) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [TwoWayBinaryTM.evalSteps_zero, TwoWayBinaryTM.initConfig_tape, default_tape_nth]
    exact (decide_eq_false (by omega)).symm
  | succ k ih =>
    rcases ih with ⟨hst, htape⟩
    rcases hcfg : writeOneRightTwoWayTM.evalSteps k with ⟨q, T⟩
    rw [hcfg] at hst htape
    dsimp only at hst
    subst hst
    rw [TwoWayBinaryTM.evalSteps_succ, hcfg, TwoWayBinaryTM.step_some,
      writeOneRightTwoWayTM_trans]
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [Turing.Tape.move_right_nth, Turing.Tape.write_nth]
    by_cases hi : i + 1 = 0
    · simp only [hi, ↓reduceIte]
      exact (decide_eq_true (by omega)).symm
    · have hiff : (-(k : ℤ) ≤ i + 1 ∧ i + 1 < 0) ↔ (-((k + 1 : ℕ) : ℤ) ≤ i ∧ i < 0) := by
        omega
      simp only [hi, ↓reduceIte, htape (i + 1), decide_eq_decide]
      exact hiff

/-- At every step $k \in \mathbb{N}$, `writeOneRightTwoWayTM` stays in working state `some 0`. -/
@[simp, grind =]
theorem writeOneRightTwoWayTM_evalSteps_state (k : ℕ) :
    (writeOneRightTwoWayTM.evalSteps k).state = some ⟨0, Nat.zero_lt_one⟩ :=
  (writeOneRightTwoWayTM_evalSteps_aux k).1

/-- After $k$ steps on the blank tape, cell $i \in \mathbb{Z}$ of `writeOneRightTwoWayTM` holds
`true` iff $-k \le i < 0$. -/
@[simp, grind =]
theorem writeOneRightTwoWayTM_evalSteps_tape_nth (k : ℕ) (i : ℤ) :
    (writeOneRightTwoWayTM.evalSteps k).tape.nth i = decide (-(k : ℤ) ≤ i ∧ i < 0) :=
  (writeOneRightTwoWayTM_evalSteps_aux k).2 i

/-- Blank-tape configurations of `writeOneRightTwoWayTM` at distinct step counts are distinct. -/
theorem writeOneRightTwoWayTM_evalSteps_injective :
    Function.Injective writeOneRightTwoWayTM.evalSteps := by
  have key : ∀ {a b : ℕ}, a < b →
      writeOneRightTwoWayTM.evalSteps a ≠ writeOneRightTwoWayTM.evalSteps b := by
    intro a b hab heq
    have hnth :=
      congrArg (fun c : TwoWayTMConfig (Fin 1) ↦ c.tape.nth (-((a + 1 : ℕ) : ℤ))) heq
    rw [writeOneRightTwoWayTM_evalSteps_tape_nth,
      writeOneRightTwoWayTM_evalSteps_tape_nth] at hnth
    have ha : ¬ (-(a : ℤ) ≤ -((a + 1 : ℕ) : ℤ) ∧ -((a + 1 : ℕ) : ℤ) < 0) := by omega
    have hb : -(b : ℤ) ≤ -((a + 1 : ℕ) : ℤ) ∧ -((a + 1 : ℕ) : ℤ) < 0 := by omega
    rw [decide_eq_false ha, decide_eq_true hb] at hnth
    exact Bool.false_ne_true hnth
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hmn (key hlt)
  · rfl
  · exact absurd hmn.symm (key hgt)

/-- `writeOneRightTwoWayTM` never halts on the blank tape. -/
theorem not_haltsOnBlank_writeOneRightTwoWayTM : ¬ writeOneRightTwoWayTM.HaltsOnBlank := by
  rintro ⟨k, hk⟩
  rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, writeOneRightTwoWayTM_evalSteps_state] at hk
  nomatch hk

/-- Non-vacuity witness on `TwoWayBinaryTM 1`: there exists a halting machine. -/
theorem exists_haltsOnBlank : ∃ M : TwoWayBinaryTM 1, M.HaltsOnBlank :=
  ⟨writeOneHaltTwoWayTM, writeOneHaltTwoWayTM_haltsOnBlank⟩

/-- For every $n \ge 1$, there exists an $n$-work-state two-way binary Turing machine that does
not halt on the blank tape. -/
theorem exists_not_haltsOnBlank_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : TwoWayBinaryTM n, ¬ M.HaltsOnBlank :=
  ⟨loopRightTwoWayTM.castLE hn,
    mt (TwoWayBinaryTM.haltsOnBlank_castLE_iff Nat.zero_lt_one hn loopRightTwoWayTM).mp
      not_haltsOnBlank_loopRightTwoWayTM⟩

/-- Non-halting via process simulation: if `M` simulates `step` from `s₀` and `seq : ℕ → α`
witnesses an infinite execution trace `seq 0 = s₀`, `step (seq k) = some (seq (k + 1))`, then
`M` does not halt on the blank tape. -/
theorem not_haltsOnBlank_of_simulatesProcess {n : ℕ} {M : TwoWayBinaryTM n}
    {α : Type*} {step : α → Option α} {s₀ : α}
    (hsim : M.SimulatesProcess step s₀) (seq : ℕ → α) (h0 : seq 0 = s₀)
    (hseq : ∀ k : ℕ, step (seq k) = some (seq (k + 1))) :
    ¬ M.HaltsOnBlank := by
  rcases hsim with ⟨enc, _, hhalt, ⟨t₀, ht₀⟩, hstep⟩
  have hreach : ∀ k : ℕ, ∃ t : ℕ, t₀ + k ≤ t ∧ M.evalSteps t = enc (seq k) := by
    intro k
    induction k with
    | zero => exact ⟨t₀, le_rfl, by rw [ht₀, h0]⟩
    | succ k ih =>
      rcases ih with ⟨t, hle, ht⟩
      rcases hstep (seq k) (seq (k + 1)) (hseq k) with ⟨d, hd, hiter⟩
      refine ⟨t + d, by omega, ?_⟩
      rw [M.evalSteps_add t d, ht, hiter]
  rintro ⟨k, hk⟩
  rcases hreach k with ⟨t, hle, ht⟩
  have ht_halt := hk.mono ((Nat.le_add_left k t₀).trans hle)
  rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, ht, hhalt (seq k), hseq k] at ht_halt
  nomatch ht_halt

/-- Non-vacuity witness for `TwoWayBinaryTM.SimulatesProcess` on an infinite transition system:
`writeOneRightTwoWayTM` faithfully simulates `k ↦ some (k + 1)` on `ℕ` from `0`. -/
theorem writeOneRightTwoWayTM_simulatesProcess :
    writeOneRightTwoWayTM.SimulatesProcess (fun k : ℕ ↦ some (k + 1)) 0 := by
  refine ⟨writeOneRightTwoWayTM.evalSteps, writeOneRightTwoWayTM_evalSteps_injective,
    fun k ↦ by rw [writeOneRightTwoWayTM_evalSteps_state]; simp, ⟨0, rfl⟩, fun s s' hs ↦ ?_⟩
  simp only [Option.some.injEq] at hs
  subst hs
  exact ⟨1, le_rfl, rfl⟩

/-- Non-vacuity witness for `TwoWayBinaryTM.SimulatesProcess` on a terminating transition system:
`writeOneHaltTwoWayTM` faithfully simulates `true ↦ some false`, `false ↦ none` on `Bool`. -/
theorem writeOneHaltTwoWayTM_simulatesProcess :
    writeOneHaltTwoWayTM.SimulatesProcess
      (fun b : Bool ↦ if b then some false else none) true := by
  refine ⟨fun b ↦ if b then writeOneHaltTwoWayTM.evalSteps 0 else writeOneHaltTwoWayTM.evalSteps 1,
    ?_, ?_, ⟨0, rfl⟩, ?_⟩
  · intro a b hab
    cases a <;> cases b <;> dsimp only at hab
    · rfl
    · rw [writeOneHaltTwoWayTM_evalSteps_one, writeOneHaltTwoWayTM_evalSteps_zero] at hab
      nomatch congrArg TwoWayTMConfig.state hab
    · rw [writeOneHaltTwoWayTM_evalSteps_zero, writeOneHaltTwoWayTM_evalSteps_one] at hab
      nomatch congrArg TwoWayTMConfig.state hab
    · rfl
  · intro b
    cases b <;> dsimp only
    · rw [writeOneHaltTwoWayTM_evalSteps_one]; simp
    · rw [writeOneHaltTwoWayTM_evalSteps_zero]; simp
  · intro s s' hs
    cases s
    · simp at hs
    · simp only [↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨1, le_rfl, rfl⟩

end WitnessesAndSimulation

end Turing
