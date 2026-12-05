module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.TapeNormalization
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalSimulation

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import Mathlib.Tactic.Linarith

/-!
# Tape Invariants, Table Splitting, and Abstract Clock-Tick Contract for Universal Simulation

This module defines the unary-state, code-tape, and work-tape invariants (`HasUnaryAt`,
`HasCodeAt`, `HasWorkAt`, `HasFencedWorkAt`), row-major table splitting for canonical
`encodeNormTM1`, the abstract clock-tick contract `TickContract` (instantiated by both
zero-cost `RegProg.skip` for space-bounded simulation and amortized binary countdown `tickClock`
for time-bounded simulation), slack-based step budgets (`StepBudget`), and the halted-state
inspector `checkHaltedState`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.encodeUnaryTape`,
  `PaperLib.Computability.SchaeferHolantKernel.HasUnaryAt`,
  `PaperLib.Computability.SchaeferHolantKernel.HasCodeAt`,
  `PaperLib.Computability.SchaeferHolantKernel.HasWorkAt`,
  `PaperLib.Computability.SchaeferHolantKernel.HasFencedWorkAt`: simulator tape invariants.
- `PaperLib.Computability.SchaeferHolantKernel.normTM1TableEntries`: row-major transition table
  entries.
- `PaperLib.Computability.SchaeferHolantKernel.TickContract`,
  `PaperLib.Computability.SchaeferHolantKernel.StepBudget`,
  `PaperLib.Computability.SchaeferHolantKernel.tickSkipContract`,
  `PaperLib.Computability.SchaeferHolantKernel.tickClock`,
  `PaperLib.Computability.SchaeferHolantKernel.tickClockContract`: clock-tick contracts.
- `PaperLib.Computability.SchaeferHolantKernel.checkHaltedState`: halted-state detector.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.encodeNormTM1_split`: row-major table
  splitting theorem around entry `(q, a, w)`.
- `PaperLib.Computability.SchaeferHolantKernel.stepBudget_seq`: sequential composition of
  slack-based step budgets.
- `PaperLib.Computability.SchaeferHolantKernel.tickClockContract_spec`: amortized binary
  countdown contract witness.
- `PaperLib.Computability.SchaeferHolantKernel.exec_checkHaltedState`: bounded halted-state
  check on unary state tapes.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 3, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Tape Invariants and Row-Major `NormTM1` Table Encoding -/

/-- Unary tape representation of a state index `q`: separator `.sep` at `-1`, `q` consecutive
`.bit true` symbols at `0, …, q - 1`, and `none` elsewhere. -/
@[expose] def encodeUnaryTape (q : ℕ) (j : ℤ) : Option SimSym :=
  if j = -1 then some .sep
  else if 0 ≤ j ∧ j < (q : ℤ) then some (.bit true)
  else none

lemma encodeUnaryTape_def (q : ℕ) (j : ℤ) :
    encodeUnaryTape q j =
      if j = -1 then some .sep else if 0 ≤ j ∧ j < (q : ℤ) then some (.bit true) else none := rfl

@[simp, grind =] lemma encodeUnaryTape_neg_one (q : ℕ) : encodeUnaryTape q (-1) = some .sep := rfl

lemma encodeUnaryTape_of_lt {q : ℕ} {j : ℤ} (h0 : 0 ≤ j) (hj : j < (q : ℤ)) :
    encodeUnaryTape q j = some (.bit true) := by
  dsimp only [encodeUnaryTape]; rw [ite_eq_right (by omega), ite_eq_left ⟨h0, hj⟩]

lemma encodeUnaryTape_of_ge {q : ℕ} {j : ℤ} (hj : (q : ℤ) ≤ j) : encodeUnaryTape q j = none := by
  dsimp only [encodeUnaryTape]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma encodeUnaryTape_of_lt_neg_one {q : ℕ} {j : ℤ} (hj : j < -1) : encodeUnaryTape q j = none := by
  dsimp only [encodeUnaryTape]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Invariant asserting that tape `i` holds unary state `q` with head parked at `q`. -/
@[expose] def HasUnaryAt {k : ℕ} {input : List Bool}
    (s : TapeState k Bool SimSym input) (i : Fin k) (q : ℕ) : Prop :=
  s.workPos i = (q : ℤ) ∧ s.work i = encodeUnaryTape q

lemma hasUnaryAt_def {k : ℕ} {input : List Bool} (s : TapeState k Bool SimSym input) (i : Fin k)
    (q : ℕ) : HasUnaryAt s i q = (s.workPos i = (q : ℤ) ∧ s.work i = encodeUnaryTape q) := rfl

/-- Invariant asserting that tape `i` holds bitstring `code` via `encodeBits code` with head at
nonnegative position `pos ≤ code.length`. -/
@[expose] def HasCodeAt {k : ℕ} {input : List Bool}
    (s : TapeState k Bool SimSym input) (i : Fin k) (code : List Bool) (pos : ℕ) : Prop :=
  pos ≤ code.length ∧ s.workPos i = (pos : ℤ) ∧ s.work i = encodeBits code

lemma hasCodeAt_def {k : ℕ} {input : List Bool} (s : TapeState k Bool SimSym input)
    (i : Fin k) (code : List Bool) (pos : ℕ) :
    HasCodeAt s i code pos = (pos ≤ code.length ∧ s.workPos i = (pos : ℤ) ∧
      s.work i = encodeBits code) := rfl

/-- Invariant asserting that unfenced tape `i` mirrors a simulated binary work tape `(w, pos)`. -/
@[expose] def HasWorkAt {k : ℕ} {input : List Bool}
    (s : TapeState k Bool SimSym input) (i : Fin k) (w : ℤ → Option Bool) (pos : ℤ) : Prop :=
  s.workPos i = pos ∧ ∀ j : ℤ, s.work i j = (w j).map SimSym.bit

lemma hasWorkAt_def {k : ℕ} {input : List Bool} (s : TapeState k Bool SimSym input)
    (i : Fin k) (w : ℤ → Option Bool) (pos : ℤ) :
    HasWorkAt s i w pos = (s.workPos i = pos ∧ ∀ j : ℤ, s.work i j = (w j).map SimSym.bit) := rfl

/-- Invariant asserting that space-fenced tape `i` mirrors a simulated binary work tape `(w, pos)`
within `[-S, S]`, flanked by `.sep` fences at `±(S + 1)` and `none` strictly beyond `S + 1`. -/
@[expose] def HasFencedWorkAt {k : ℕ} {input : List Bool}
    (s : TapeState k Bool SimSym input) (i : Fin k) (S : ℕ)
    (w : ℤ → Option Bool) (pos : ℤ) : Prop :=
  |pos| ≤ (S : ℤ) ∧ s.workPos i = pos ∧
  (∀ j : ℤ, |j| ≤ (S : ℤ) → s.work i j = (w j).map SimSym.bit) ∧
  s.work i (-(S + 1 : ℤ)) = some .sep ∧ s.work i (S + 1 : ℤ) = some .sep ∧
  (∀ j : ℤ, (S + 1 : ℤ) < |j| → s.work i j = none)

lemma hasFencedWorkAt_def {k : ℕ} {input : List Bool} (s : TapeState k Bool SimSym input)
    (i : Fin k) (S : ℕ) (w : ℤ → Option Bool) (pos : ℤ) :
    HasFencedWorkAt s i S w pos = (|pos| ≤ (S : ℤ) ∧ s.workPos i = pos ∧
      (∀ j : ℤ, |j| ≤ (S : ℤ) → s.work i j = (w j).map SimSym.bit) ∧
      s.work i (-(S + 1 : ℤ)) = some .sep ∧ s.work i (S + 1 : ℤ) = some .sep ∧
      (∀ j : ℤ, (S + 1 : ℤ) < |j| → s.work i j = none)) := rfl

/-- Row-major index of an `Option Bool` symbol (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
@[expose] def optBoolIdx : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

@[simp, grind =] lemma optBoolIdx_none : optBoolIdx none = 0 := rfl

@[simp, grind =] lemma optBoolIdx_some_false : optBoolIdx (some false) = 1 := rfl

@[simp, grind =] lemma optBoolIdx_some_true : optBoolIdx (some true) = 2 := rfl

lemma optBoolIdx_lt (o : Option Bool) : optBoolIdx o < 3 := by
  rcases o with _ | (_ | _) <;> decide

/-- Explicit list of all `9 * (N.numStates + 3)` transition outputs of `N : NormTM1` in row-major
order `(q, a, w)`. -/
@[expose] def normTM1TableEntries (N : NormTM1) :
    List (Fin (N.numStates + 3) × Option Bool × HeadMove × HeadMove) :=
  ((List.finRange (N.numStates + 3)).flatMap fun q ↦
    ([none, some false, some true] : List (Option Bool)).flatMap fun a ↦
      ([none, some false, some true] : List (Option Bool)).map fun w ↦ (q, a, w)).map
    fun ⟨q, a, w⟩ ↦ N.δ q a w

lemma length_normTM1TableEntries (N : NormTM1) :
    (normTM1TableEntries N).length = (N.numStates + 3) * 9 := by
  simp [normTM1TableEntries, List.length_flatMap]

private lemma keyPairs_getElem? (m j : ℕ) (hj : j < m) (a w : Option Bool) :
    ((List.finRange m).flatMap fun q ↦
      ([none, some false, some true] : List (Option Bool)).flatMap fun a' ↦
        ([none, some false, some true] : List (Option Bool)).map fun w' ↦ (q, a', w'))[
          j * 9 + optBoolIdx a * 3 + optBoolIdx w]? =
      some (⟨j, hj⟩, a, w) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [List.finRange_succ, List.flatMap_cons]
    by_cases hj0 : j = 0
    · subst hj0
      have hlt : optBoolIdx a * 3 + optBoolIdx w < 9 := by
        have := optBoolIdx_lt a; have := optBoolIdx_lt w; omega
      rw [List.getElem?_append_left (by simp; omega)]
      rcases a with _ | (_ | _) <;> rcases w with _ | (_ | _) <;> simp [optBoolIdx]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hpref : (([none, some false, some true] : List (Option Bool)).flatMap fun a' ↦
          ([none, some false, some true] : List (Option Bool)).map fun w' ↦
            ((0 : Fin (m + 1)), a', w')).length = 9 := by simp
      rw [List.getElem?_append_right (by rw [hpref]; omega), hpref]
      have hmap : ((List.finRange m).map Fin.succ).flatMap (fun q ↦
            ([none, some false, some true] : List (Option Bool)).flatMap fun a' ↦
              ([none, some false, some true] : List (Option Bool)).map fun w' ↦ (q, a', w')) =
          ((List.finRange m).flatMap fun q ↦
            ([none, some false, some true] : List (Option Bool)).flatMap fun a' ↦
              ([none, some false, some true] : List (Option Bool)).map fun w' ↦ (q, a', w')).map
            fun p ↦ (p.1.succ, p.2) := by
        clear * -
        induction List.finRange m with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append]; exact congrArg (_ ++ ·) iht
      rw [hmap, show (j' + 1) * 9 + optBoolIdx a * 3 + optBoolIdx w - 9 =
        j' * 9 + optBoolIdx a * 3 + optBoolIdx w by omega, List.getElem?_map,
        ih j' (by omega)]
      rfl

/-- Exact entry lookup in `normTM1TableEntries N`. -/
lemma normTM1TableEntries_getElem? (N : NormTM1) (q : Fin (N.numStates + 3)) (a w : Option Bool) :
    (normTM1TableEntries N)[q.val * 9 + optBoolIdx a * 3 + optBoolIdx w]? = some (N.δ q a w) := by
  dsimp only [normTM1TableEntries]
  rw [List.getElem?_map, keyPairs_getElem? (N.numStates + 3) q.val q.isLt a w]
  rfl

/-- Explicit row-major table formula for canonical `encodeNormTM1`. -/
lemma encodeNormTM1_eq_table (N : NormTM1) :
    encodeNormTM1 N = encodeUnaryPref N.numStates ++
      (normTM1TableEntries N).flatMap (encodeTransitionEntry N.numStates) :=
  encodeNormTM1_eq_flatMap N

/-- Exact split of `encodeNormTM1 N ++ pad` around transition entry `(q, a, w)`. -/
lemma encodeNormTM1_split (N : NormTM1) (q : Fin (N.numStates + 3))
    (a w : Option Bool) (pad : List Bool) :
    let idx := q.val * 9 + optBoolIdx a * 3 + optBoolIdx w
    let es := normTM1TableEntries N
    encodeNormTM1 N ++ pad =
      encodeUnaryPref N.numStates ++
        (es.take idx).flatMap (encodeTransitionEntry N.numStates) ++
        encodeTransitionEntry N.numStates (N.δ q a w) ++
        ((es.drop (idx + 1)).flatMap (encodeTransitionEntry N.numStates) ++ pad) := by
  intro idx es
  have hlt : idx < es.length := by
    rw [length_normTM1TableEntries]
    have hq := q.isLt; have ha := optBoolIdx_lt a; have hw := optBoolIdx_lt w
    omega
  have hget : es[idx] = N.δ q a w := by
    have h := normTM1TableEntries_getElem? N q a w
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  have hlist : es = es.take idx ++ [N.δ q a w] ++ es.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx es).symm
    have h2 : es.drop idx = es[idx] :: es.drop (idx + 1) := List.drop_eq_getElem_cons hlt
    rw [h2, hget] at h1
    simpa [List.append_assoc] using h1
  rw [encodeNormTM1_eq_table]
  conv_lhs => rw [show normTM1TableEntries N = es from rfl, hlist]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-! ### Section 2: Abstract Clock-Tick Contract `TickContract` and `tickClock` -/

/-- State invariant predicate on a `k`-tape `SimSym` configuration. -/
abbrev SimInv (k : ℕ) (input : List Bool) : Type := TapeState k Bool SimSym input → Prop

/-- Contract satisfied by a clock-tick subroutine `tick` executed inside universal simulation loops.
The predicate `mod` marks tapes that `tick` is allowed to modify (empty in space mode, `{clk}` in
time mode). -/
structure TickContract {k : ℕ} {input : List Bool}
    (tick : RegProg SimReg k Bool SimSym) (mod : Fin k → Prop) (bound : ℕ)
    (Inv : SimInv k input) where
  /-- Nonnegative step potential paid down by live clock ticks. -/
  Φ : TapeState k Bool SimSym input → ℕ
  /-- Remaining guaranteed live ticks before the clock can expire. -/
  rem : TapeState k Bool SimSym input → ℕ
  /-- Step slack released by each live clock tick (`steps + Φ s' + C ≤ Φ s`). -/
  C : ℕ
  /-- One-time step overhead paid when `rem = 0` triggers halting. -/
  haltCost : ℕ
  /-- Space safety of `Inv`. -/
  inv_space : ∀ s, Inv s → s.UsesSpace bound
  /-- Execution when `r.halted = true`: at most 1 step, leaving register and tapes unchanged. -/
  exec_halted : ∀ r s, Inv s → r.halted = true →
    ∃ r' s' steps, tick.Exec input (r, s) (r', s') steps bound ∧
      r' = r ∧ s' = s ∧ steps ≤ 1
  /-- Execution when `r.halted = false`: modifies only `mod` tapes and preserves carry/symbol/move
  fields of `SimReg`; stays live when `0 < rem s`, or halts cleanly with `acc = false` when
  `rem s = 0`. -/
  exec_live : ∀ r s, Inv s → r.halted = false →
    ∃ r' s' steps, tick.Exec input (r, s) (r', s') steps bound ∧
      r'.carry = r.carry ∧ r'.symA = r.symA ∧ r'.symW = r.symW ∧
      r'.wOut = r.wOut ∧ r'.dIn = r.dIn ∧ r'.dW = r.dW ∧
      s'.inPos = s.inPos ∧
      (∀ j : Fin k, ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      Inv s' ∧
      ((0 < rem s → r'.halted = false ∧ r'.acc = r.acc ∧ rem s ≤ rem s' + 1 ∧
          steps + Φ s' + C ≤ Φ s) ∧
       (rem s = 0 → r'.halted = true ∧ r'.acc = false ∧ rem s' = 0 ∧
          steps + Φ s' ≤ Φ s + haltCost))

/-- State invariant predicate parameterized by a `TickContract`. -/
@[expose] def TickContract.Inv {k : ℕ} {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (_ : TickContract (input := input) tick mod bound Inv) :
    SimInv k input := Inv

/-- Locality predicate asserting that a `TickContract`'s invariant, potential, and remaining ticks
depend only on `mod` tapes and overall workspace safety. -/
@[expose] def TickLocal {k : ℕ} {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv) : Prop :=
  ∀ (a b : TapeState k Bool SimSym input),
    (∀ j, mod j → b.work j = a.work j ∧ b.workPos j = a.workPos j) →
    b.UsesSpace bound → tc.Inv a → tc.Inv b ∧ tc.Φ b = tc.Φ a ∧ tc.rem b = tc.rem a

/-- Trivial zero-cost `TickContract` for `RegProg.skip` (used in space-bounded simulation),
parameterized by an arbitrary guaranteed tick budget `budget`. -/
@[expose] def tickSkipContract {k : ℕ} {input : List Bool} (bound budget : ℕ) :
    TickContract (k := k) (input := input) RegProg.skip (fun _ ↦ False) bound
      (fun s ↦ s.UsesSpace bound) where
  Φ _ := 0
  rem _ := budget + 1
  C := 0
  haltCost := 0
  inv_space _ h := h
  exec_halted r s _ _ := ⟨r, s, 0, RegProg.Exec.skip, rfl, rfl, Nat.zero_le 1⟩
  exec_live r s hs hlive :=
    ⟨r, s, 0, RegProg.Exec.skip, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, hs,
      ⟨fun _ ↦ ⟨hlive, rfl, by omega, by omega⟩, fun h ↦ by omega⟩⟩

lemma tickLocal_skip {k : ℕ} {input : List Bool} (bound budget : ℕ) :
    TickLocal (tickSkipContract (k := k) (input := input) bound budget) := by
  intro _ _ _ hb _; exact ⟨hb, rfl, rfl⟩

/-- Guarded binary clock-decrement program on tape `clk`: when `!r.halted`, decrements the binary
counter on `clk` and sets `halted := true, acc := false` if the counter was already zero. -/
def tickClock {k : ℕ} (clk : Fin k) : RegProg SimReg k Bool SimSym :=
  RegProg.ite (fun r _ _ ↦ !r.halted)
    (RegProg.seq (decOrZeroBin clk)
      (.act fun r _ w ↦
        (if r.ok then r else { r with halted := true, acc := false }, w, .stay, fun _ ↦ .stay)))
    .skip

private noncomputable def clockValOn {k : ℕ} {input : List Bool} (clk : Fin k)
    (s : TapeState k Bool SimSym input) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ v : List Bool, HasBinAt s clk v then bitsVal h.choose else 0

private noncomputable def clockZerosOn {k : ℕ} {input : List Bool} (clk : Fin k)
    (s : TapeState k Bool SimSym input) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ v : List Bool, HasBinAt s clk v then zerosCount h.choose else 0

private lemma encodeBits_injective {u v : List Bool} (h : encodeBits u = encodeBits v) :
    u = v := by
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrFun h (u.length : ℤ)
      rw [encodeBits_ge_len le_rfl, encodeBits_nat hlt] at h1; cases h1
    · have h1 := congrFun h (v.length : ℤ)
      rw [encodeBits_nat hgt, encodeBits_ge_len le_rfl] at h1; cases h1
  apply List.ext_getElem hlen
  intro d hd1 hd2
  have h1 := congrFun h (d : ℤ)
  rw [encodeBits_nat hd1, encodeBits_nat hd2, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd1, List.getElem?_eq_getElem hd2] at h1
  simpa using h1

private lemma hasBinAt_unique' {k : ℕ} {input : List Bool} (s : TapeState k Bool SimSym input)
    (i : Fin k) {u v : List Bool} (hu : HasBinAt s i u) (hv : HasBinAt s i v) : u = v :=
  encodeBits_injective (hu.2.symm.trans hv.2)

private lemma clockValOn_eq {k : ℕ} {input : List Bool} (clk : Fin k)
    {s : TapeState k Bool SimSym input} {v : List Bool} (h : HasBinAt s clk v) :
    clockValOn clk s = bitsVal v := by
  classical
  have hex : ∃ u : List Bool, HasBinAt s clk u := ⟨v, h⟩
  dsimp only [clockValOn]; rw [dite_eq_left hex, hasBinAt_unique' s clk hex.choose_spec h]

private lemma clockZerosOn_eq {k : ℕ} {input : List Bool} (clk : Fin k)
    {s : TapeState k Bool SimSym input} {v : List Bool} (h : HasBinAt s clk v) :
    clockZerosOn clk s = zerosCount v := by
  classical
  have hex : ∃ u : List Bool, HasBinAt s clk u := ⟨v, h⟩
  dsimp only [clockZerosOn]; rw [dite_eq_left hex, hasBinAt_unique' s clk hex.choose_spec h]

/-- Amortized `TickContract` for `tickClock clk` with fixed binary counter width `len₀` and
potential weight `weight ≥ 14`, releasing `weight - 14` steps per live tick. -/
noncomputable def tickClockContract {k : ℕ} {input : List Bool} (clk : Fin k)
    (len₀ bound weight : ℕ) (hb : max 1 len₀ ≤ bound) (hw : 14 ≤ weight) :
    TickContract (k := k) (input := input) (tickClock clk) (fun j ↦ j = clk) bound
      (fun s ↦ (∃ v : List Bool, HasBinAt s clk v ∧ v.length = len₀) ∧ s.UsesSpace bound) where
  Φ s := weight * clockValOn clk s + 4 * clockZerosOn clk s
  rem s := clockValOn clk s
  C := weight - 14
  haltCost := 4 * len₀ + 10
  inv_space _ h := h.2
  exec_halted r s hs hh :=
    ⟨r, s, 1, RegProg.Exec.ite_false hs.2 (by simp [hh]) .skip, rfl, rfl, le_rfl⟩
  exec_live r s hs hlive := by
    rcases hs with ⟨⟨v, hv, hvlen⟩, hsp⟩
    have hbv : max 1 v.length ≤ bound := by simpa [hvlen] using hb
    rcases exec_decOrZeroBin clk (r := r) hbv hsp hv with
      ⟨s₁, st₁, he₁, hst₁, hpot₁, hv₁, hmod₁, hsp₁⟩
    let r₁ : SimReg := { r with ok := decide (0 < bitsVal v) }
    let fFin : RegTapeAction SimReg k Bool SimSym :=
      fun r _ w ↦ (if r.ok then r else { r with halted := true, acc := false },
        w, .stay, fun _ ↦ .stay)
    have hact_s : s₁.apply (fFin.toTapeAction r₁) = s₁ := by
      apply TapeState.ext
      · simp [fFin, RegTapeAction.toTapeAction_apply]
      · funext j; simp [fFin, RegTapeAction.toTapeAction_apply]
      · funext j; simp [fFin, RegTapeAction.toTapeAction_apply]
    have hact := RegProg.Exec.act (f := fFin) (r := r₁) (s := s₁) hsp₁ (by rw [hact_s]; exact hsp₁)
    rw [hact_s] at hact
    have heTot : (tickClock clk).Exec input (r, s)
        ((fFin r₁ (input[s₁.inPos]?) (fun i ↦ s₁.work i (s₁.workPos i))).1, s₁)
        ((st₁ + 1) + 1) bound :=
      RegProg.Exec.ite_true (rs₁ := (r, s)) hsp (by simp [hlive]) (he₁.seq hact)
    by_cases hpos : 0 < bitsVal v
    · have hr1ok : r₁.ok = true := by simp [r₁, hpos]
      have hfin_eq : (fFin r₁ (input[s₁.inPos]?) (fun i ↦ s₁.work i (s₁.workPos i))).1 = r₁ := by
        simp [fFin, hr1ok]
      rw [hfin_eq] at heTot
      simp only [hpos, ↓reduceIte] at hv₁
      have hlen₁ : (decBits v).length = len₀ := by rw [length_decBits, hvlen]
      have hval₀ : clockValOn clk s = bitsVal v := clockValOn_eq clk hv
      have hval₁ : clockValOn clk s₁ = bitsVal v - 1 := by
        rw [clockValOn_eq clk hv₁, bitsVal_decBits hpos]
      have hzer₀ : clockZerosOn clk s = zerosCount v := clockZerosOn_eq clk hv
      have hzer₁ : clockZerosOn clk s₁ = zerosCount (decBits v) := clockZerosOn_eq clk hv₁
      refine ⟨r₁, s₁, (st₁ + 1) + 1, heTot, rfl, rfl, rfl, rfl, rfl, rfl, hmod₁.1, hmod₁.2,
        ⟨⟨decBits v, hv₁, hlen₁⟩, hsp₁⟩, ⟨fun _ ↦ ?_, fun h0 ↦ by omega⟩⟩
      refine ⟨hlive, rfl, by omega, ?_⟩
      have hp := hpot₁ hpos
      have hmul : weight * (bitsVal v - 1) + weight = weight * bitsVal v := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
      rw [hval₀, hval₁, hzer₀, hzer₁]
      omega
    · have hbv0 : bitsVal v = 0 := Nat.eq_zero_of_not_pos hpos
      have hr1ok : r₁.ok = false := by simp [r₁, hbv0]
      let rEnd : SimReg := { r₁ with halted := true, acc := false }
      have hfin_eq : (fFin r₁ (input[s₁.inPos]?) (fun i ↦ s₁.work i (s₁.workPos i))).1 = rEnd := by
        simp [fFin, hr1ok, rEnd]
      rw [hfin_eq] at heTot
      simp only [hpos, ↓reduceIte] at hv₁ hst₁
      have hval₀ : clockValOn clk s = 0 := by rw [clockValOn_eq clk hv, hbv0]
      have hval₁ : clockValOn clk s₁ = 0 := by rw [clockValOn_eq clk hv₁, hbv0]
      have hzer₀ : clockZerosOn clk s = zerosCount v := clockZerosOn_eq clk hv
      have hzer₁ : clockZerosOn clk s₁ = zerosCount v := clockZerosOn_eq clk hv₁
      refine ⟨rEnd, s₁, (st₁ + 1) + 1, heTot, rfl, rfl, rfl, rfl, rfl, rfl, hmod₁.1, hmod₁.2,
        ⟨⟨v, hv₁, hvlen⟩, hsp₁⟩, ⟨fun hlt ↦ by omega, fun _ ↦ ?_⟩⟩
      refine ⟨rfl, rfl, hval₁, ?_⟩
      rw [hval₀, hval₁, hzer₀, hzer₁]
      omega

lemma tickLocal_clock {k : ℕ} {input : List Bool} (clk : Fin k)
    (len₀ bound weight : ℕ) (hb : max 1 len₀ ≤ bound) (hw : 14 ≤ weight) :
    TickLocal (tickClockContract (input := input) clk len₀ bound weight hb hw) := by
  rintro a b hmod hbSp ⟨⟨v, hv, hvlen⟩, _⟩
  have hc := hmod clk rfl
  have hvb : HasBinAt b clk v := ⟨hc.2.trans hv.1, hc.1.trans hv.2⟩
  refine ⟨⟨⟨v, hvb, hvlen⟩, hbSp⟩, ?_, ?_⟩
  · dsimp only [tickClockContract]
    rw [clockValOn_eq clk hvb, clockValOn_eq clk hv, clockZerosOn_eq clk hvb,
      clockZerosOn_eq clk hv]
  · dsimp only [tickClockContract]
    rw [clockValOn_eq clk hvb, clockValOn_eq clk hv]

/-- Public API for `tickClockContract`: exposes `C`, `haltCost`, and the invariant, potential, and
remaining ticks on any tape state carrying a binary counter `v` of width `len₀`. -/
lemma tickClockContract_spec {k : ℕ} {input : List Bool} (clk : Fin k)
    (len₀ bound weight : ℕ) (hb : max 1 len₀ ≤ bound) (hw : 14 ≤ weight) :
    let tc := tickClockContract (input := input) clk len₀ bound weight hb hw
    tc.C = weight - 14 ∧ tc.haltCost = 4 * len₀ + 10 ∧
    ∀ {s : TapeState k Bool SimSym input} {v : List Bool},
      HasBinAt s clk v → v.length = len₀ → s.UsesSpace bound →
      tc.Inv s ∧ tc.Φ s = weight * bitsVal v + 4 * zerosCount v ∧ tc.rem s = bitsVal v := by
  refine ⟨rfl, rfl, fun hv hlen hsp ↦ ⟨⟨⟨_, hv, hlen⟩, hsp⟩, ?_, ?_⟩⟩
  · dsimp only [tickClockContract]; rw [clockValOn_eq clk hv, clockZerosOn_eq clk hv]
  · dsimp only [tickClockContract]; rw [clockValOn_eq clk hv]

/-- Unified step-potential accounting across live (releasing at least `slack` excess steps),
aborting (`tc.haltCost + cAbort`), and already-halted (`cHalt`) executions. -/
@[expose] def StepBudget {k : ℕ} {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (r r' : SimReg) (s s' : TapeState k Bool SimSym input)
    (steps slack cAbort cHalt : ℕ) : Prop :=
  steps + tc.Φ s' + (if !r.halted && !r'.halted then slack else 0) ≤
    tc.Φ s + (if r.halted then cHalt else if r'.halted then tc.haltCost + cAbort else 0)

lemma stepBudget_def {k : ℕ} {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (r r' : SimReg) (s s' : TapeState k Bool SimSym input) (steps slack cAbort cHalt : ℕ) :
    StepBudget tc r r' s s' steps slack cAbort cHalt =
      (steps + tc.Φ s' + (if !r.halted && !r'.halted then slack else 0) ≤
        tc.Φ s + (if r.halted then cHalt else if r'.halted then tc.haltCost + cAbort else 0)) := rfl

lemma stepBudget_seq {k : ℕ} {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} {tc : TickContract (input := input) tick mod bound Inv}
    {r₀ r₁ r₂ : SimReg} {s₀ s₁ s₂ : TapeState k Bool SimSym input}
    {t₁ t₂ sl₁ cA₁ cH₁ sl₂ cA₂ cH₂ : ℕ}
    (hm₁ : r₀.halted = true → r₁.halted = true)
    (hm₂ : r₁.halted = true → r₂.halted = true)
    (h₁ : StepBudget tc r₀ r₁ s₀ s₁ t₁ sl₁ cA₁ cH₁)
    (h₂ : StepBudget tc r₁ r₂ s₁ s₂ t₂ sl₂ cA₂ cH₂) :
    StepBudget tc r₀ r₂ s₀ s₂ (t₁ + t₂)
      (sl₁ + sl₂) (max (cA₁ + cH₂) cA₂) (cH₁ + cH₂) := by
  dsimp only [StepBudget] at h₁ h₂ ⊢
  cases hr0 : r₀.halted <;> cases hr1 : r₁.halted <;> cases hr2 : r₂.halted <;>
    simp only [hr0, hr1, hr2, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte] at h₁ h₂ ⊢
  all_goals try exact absurd (hm₁ hr0) (by rw [hr1]; decide)
  all_goals try exact absurd (hm₂ hr1) (by rw [hr2]; decide)
  all_goals omega

lemma stepBudget_mono {k : ℕ} {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} {tc : TickContract (input := input) tick mod bound Inv}
    {r r' : SimReg} {s s' : TapeState k Bool SimSym input}
    {steps sl₁ cA₁ cH₁ sl₂ cA₂ cH₂ : ℕ}
    (h : StepBudget tc r r' s s' steps sl₁ cA₁ cH₁)
    (hS : sl₂ ≤ sl₁) (hA : cA₁ ≤ cA₂) (hH : cH₁ ≤ cH₂) :
    StepBudget tc r r' s s' steps sl₂ cA₂ cH₂ := by
  dsimp only [StepBudget] at h ⊢
  cases hr : r.halted <;> cases hr' : r'.halted <;>
    simp only [hr, hr', Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte] at h ⊢ <;> omega

/-! ### Section 3: Single-Tape Action Helpers and `checkHaltedState` -/

/-- Lift a single-tape register action on tape `i` to a `RegTapeAction`. -/
@[expose] def stepOne {k : ℕ} (i : Fin k)
    (f : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove) :
    RegTapeAction SimReg k Bool SimSym :=
  fun r _ w ↦
    let res := f r (w i)
    (res.1, fun j ↦ if j = i then res.2.1 else w j, .stay,
      fun j ↦ if j = i then res.2.2 else .stay)

lemma exec_stepOne {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ}
    (f : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove)
    (hs : s.UsesSpace bound)
    (hpos : |s.workPos i + (f r (s.work i (s.workPos i))).2.2.toInt| ≤ (bound : ℤ)) :
    let res := f r (s.work i (s.workPos i))
    let s' := s.apply ((stepOne i f).toTapeAction r)
    (RegProg.act (stepOne i f)).Exec input (r, s) (res.1, s') 1 bound ∧
    s'.inPos = s.inPos ∧
    s'.workPos i = s.workPos i + res.2.2.toInt ∧
    s'.work i = Function.update (s.work i) (s.workPos i) res.2.1 ∧
    OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hs' : (s.apply ((stepOne i f).toTapeAction r)).UsesSpace bound := by
    intro j
    by_cases hj : j = i
    · subst hj
      refine ⟨by simpa [stepOne, RegTapeAction.toTapeAction_apply] using hpos,
        fun p hp ↦ ?_⟩
      simp only [TapeState.apply_work, stepOne, RegTapeAction.toTapeAction_apply, ↓reduceIte]
      have hne : p ≠ s.workPos j := by
        intro heq; subst heq; exact absurd (hs j).1 (not_le_of_gt hp)
      rw [Function.update_of_ne hne]
      exact (hs j).2 p hp
    · simpa [stepOne, RegTapeAction.toTapeAction_apply, hj] using hs j
  have hin : (s.apply ((stepOne i f).toTapeAction r)).inPos = s.inPos := by
    simp [stepOne, RegTapeAction.toTapeAction_apply]
  refine ⟨RegProg.Exec.act (f := stepOne i f) (r := r) hs hs', hin, ?_, ?_, ⟨hin, fun j hj ↦ ?_⟩,
    hs'⟩
  · simp [stepOne, RegTapeAction.toTapeAction_apply]
  · funext p; simp [stepOne, RegTapeAction.toTapeAction_apply]
  · simp [stepOne, RegTapeAction.toTapeAction_apply, hj]

lemma exec_stepOne_keep {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} (d : HeadMove)
    (f : SimReg → SimReg) (hs : s.UsesSpace bound)
    (hpos : |s.workPos i + d.toInt| ≤ (bound : ℤ)) :
    let s' := s.apply ((stepOne i fun r sym ↦ (f r, sym, d)).toTapeAction r)
    (RegProg.act (stepOne i fun r sym ↦ (f r, sym, d))).Exec input (r, s) (f r, s') 1 bound ∧
    s'.inPos = s.inPos ∧ s'.workPos i = s.workPos i + d.toInt ∧
    s'.work i = s.work i ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have h := exec_stepOne i (r := r) (fun r sym ↦ (f r, sym, d)) hs hpos
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [h.2.2.2.1, Function.update_eq_self]

/-- Constant-time check on unary state tape `stateT`: sets `halted := true, acc := true` when
`q = 1`, `halted := true, acc := false` when `q = 2`, and leaves `r.halted = false` otherwise,
returning the head of `stateT` to position `q`. -/
def checkHaltedState {k : ℕ} (stateT : Fin k) : RegProg SimReg k Bool SimSym :=
  RegProg.ite (fun r _ _ ↦ !r.halted)
    (RegProg.seq
      (.act (stepOne stateT fun r sym ↦ (r, sym, .left)))
      (RegProg.ite (fun _ _ w ↦ decide (w stateT = some .sep))
        (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))
        (RegProg.seq
          (.act (stepOne stateT fun r sym ↦ (r, sym, .left)))
          (RegProg.ite (fun _ _ w ↦ decide (w stateT = some .sep))
            (RegProg.seq
              (.act (stepOne stateT fun r sym ↦
                ({ r with halted := true, acc := true }, sym, .right)))
              (.act (stepOne stateT fun r sym ↦ (r, sym, .right))))
            (RegProg.seq
              (.act (stepOne stateT fun r sym ↦ (r, sym, .left)))
              (RegProg.ite (fun _ _ w ↦ decide (w stateT = some .sep))
                (RegProg.seq
                  (.act (stepOne stateT fun r sym ↦
                    ({ r with halted := true, acc := false }, sym, .right)))
                  (RegProg.seq
                    (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))
                    (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))))
                (RegProg.seq
                  (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))
                  (RegProg.seq
                    (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))
                    (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))))))))))
    .skip

/-- Exact correctness of `checkHaltedState`: leaves all tapes unchanged, takes at most `10` steps,
and detects `q = 1` (accept) or `q = 2` (reject). -/
theorem exec_checkHaltedState {k : ℕ} (stateT : Fin k) {input : List Bool}
    {r : SimReg} {s : TapeState k Bool SimSym input} {bound q : ℕ}
    (hb : max 1 q ≤ bound) (hs : s.UsesSpace bound)
    (hu : r.halted = false → HasUnaryAt s stateT q) :
    let r' :=
      if r.halted then r
      else if q = 1 then { r with halted := true, acc := true }
      else if q = 2 then { r with halted := true, acc := false }
      else r
    ∃ steps : ℕ, (checkHaltedState stateT).Exec input (r, s) (r', s) steps bound ∧ steps ≤ 10 := by
  by_cases hh : r.halted = true
  · refine ⟨1, ?_, by omega⟩
    simp only [checkHaltedState, hh, ↓reduceIte]
    exact RegProg.Exec.ite_false hs (by simp [hh]) RegProg.Exec.skip
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    rcases hu hlive with ⟨hpos, hw⟩
    have hb1 : (1 : ℤ) ≤ bound := by have := le_trans (le_max_left 1 q) hb; omega
    have hq_le : (q : ℤ) ≤ bound := by have := le_trans (le_max_right 1 q) hb; omega
    have hL1 := exec_stepOne_keep stateT (r := r) .left (fun r ↦ r) hs
      (by rw [hpos, HeadMove.toInt_left]; exact abs_le.mpr ⟨by omega, by omega⟩)
    set s1 := s.apply ((stepOne stateT fun r sym ↦ (r, sym, .left)).toTapeAction r)
    have hs1_p : s1.workPos stateT = (q : ℤ) - 1 := by
      have := hL1.2.2.1; rw [hpos, HeadMove.toInt_left] at this; omega
    have hs1_w : s1.work stateT = encodeUnaryTape q := hL1.2.2.2.1.trans hw
    have hEqS : ∀ s' : TapeState k Bool SimSym input,
        s'.inPos = s.inPos → s'.workPos stateT = s.workPos stateT →
        s'.work stateT = s.work stateT → OnlyModifies stateT s s' → s' = s := by
      intro s' hin hp hw' hm
      apply TapeState.ext hin
      · funext j; by_cases hj : j = stateT
        · subst hj; exact hw'
        · exact (hm.2 j hj).1
      · funext j; by_cases hj : j = stateT
        · subst hj; exact hp
        · exact (hm.2 j hj).2
    rcases q with _ | q
    · have hsep1 : s1.work stateT (s1.workPos stateT) = some .sep := by
        rw [hs1_w, hs1_p]; rfl
      have hR1 := exec_stepOne_keep stateT (r := r) .right (fun r ↦ r) hL1.2.2.2.2.2
        (by rw [hs1_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
      set s2 := s1.apply ((stepOne stateT fun r sym ↦ (r, sym, .right)).toTapeAction r)
      have hs2 : s2 = s := hEqS s2 (hR1.2.1.trans hL1.2.1)
        (by rw [hR1.2.2.1, hs1_p, hpos, HeadMove.toInt_right]; omega)
        (hR1.2.2.2.1.trans hL1.2.2.2.1) (hL1.2.2.2.2.1.trans hR1.2.2.2.2.1)
      refine ⟨(1 + (1 + 1)) + 1, ?_, by omega⟩
      have hExec : (checkHaltedState stateT).Exec input (r, s) (r, s2) ((1 + (1 + 1)) + 1) bound :=
        RegProg.Exec.ite_true hs (by simp [hlive])
          (hL1.1.seq (RegProg.Exec.ite_true hL1.2.2.2.2.2 (by simp [hsep1]) hR1.1))
      rw [hs2] at hExec
      simpa [hlive] using hExec
    · have hne1 : s1.work stateT (s1.workPos stateT) ≠ some .sep := by
        rw [hs1_w, hs1_p, encodeUnaryTape_of_lt (by omega) (by omega)]; simp
      have hL2 := exec_stepOne_keep stateT (r := r) .left (fun r ↦ r) hL1.2.2.2.2.2
        (by rw [hs1_p, HeadMove.toInt_left]; exact abs_le.mpr ⟨by omega, by omega⟩)
      set s2 := s1.apply ((stepOne stateT fun r sym ↦ (r, sym, .left)).toTapeAction r)
      have hs2_p : s2.workPos stateT = (q : ℤ) - 1 := by
        have := hL2.2.2.1; rw [hs1_p, HeadMove.toInt_left] at this; omega
      have hs2_w : s2.work stateT = encodeUnaryTape (q + 1) := hL2.2.2.2.1.trans hs1_w
      rcases q with _ | q
      · have hsep2 : s2.work stateT (s2.workPos stateT) = some .sep := by
          rw [hs2_w, hs2_p]; rfl
        let rA : SimReg := { r with halted := true, acc := true }
        have hR1 := exec_stepOne_keep stateT (r := r) .right
          (fun r ↦ { r with halted := true, acc := true }) hL2.2.2.2.2.2
          (by rw [hs2_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
        set s3 := s2.apply ((stepOne stateT fun r sym ↦
          ({ r with halted := true, acc := true }, sym, .right)).toTapeAction r)
        have hs3_p : s3.workPos stateT = 0 := by
          have := hR1.2.2.1; rw [hs2_p, HeadMove.toInt_right] at this; omega
        have hR2 := exec_stepOne_keep stateT (r := rA) .right (fun r ↦ r) hR1.2.2.2.2.2
          (by rw [hs3_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
        set s4 := s3.apply ((stepOne stateT fun r sym ↦ (r, sym, .right)).toTapeAction rA)
        have hs4 : s4 = s := hEqS s4
          (hR2.2.1.trans (hR1.2.1.trans (hL2.2.1.trans hL1.2.1)))
          (by rw [hR2.2.2.1, hs3_p, hpos, HeadMove.toInt_right]; omega)
          (hR2.2.2.2.1.trans (hR1.2.2.2.1.trans (hL2.2.2.2.1.trans hL1.2.2.2.1)))
          (((hL1.2.2.2.2.1.trans hL2.2.2.2.2.1).trans hR1.2.2.2.2.1).trans hR2.2.2.2.2.1)
        refine ⟨(1 + ((1 + ((1 + 1) + 1)) + 1)) + 1, ?_, by omega⟩
        have hExec : (checkHaltedState stateT).Exec input (r, s) (rA, s4)
            ((1 + ((1 + ((1 + 1) + 1)) + 1)) + 1) bound :=
          RegProg.Exec.ite_true hs (by simp [hlive])
            (hL1.1.seq (RegProg.Exec.ite_false hL1.2.2.2.2.2 (by simp [hne1])
              (hL2.1.seq (RegProg.Exec.ite_true hL2.2.2.2.2.2 (by simp [hsep2])
                (hR1.1.seq hR2.1)))))
        rw [hs4] at hExec; simpa [rA, hlive] using hExec
      · have hne2 : s2.work stateT (s2.workPos stateT) ≠ some .sep := by
          rw [hs2_w, hs2_p, encodeUnaryTape_of_lt (by omega) (by omega)]; simp
        have hL3 := exec_stepOne_keep stateT (r := r) .left (fun r ↦ r) hL2.2.2.2.2.2
          (by rw [hs2_p, HeadMove.toInt_left]; exact abs_le.mpr ⟨by omega, by omega⟩)
        set s3 := s2.apply ((stepOne stateT fun r sym ↦ (r, sym, .left)).toTapeAction r)
        have hs3_p : s3.workPos stateT = (q : ℤ) - 1 := by
          have := hL3.2.2.1; rw [hs2_p, HeadMove.toInt_left] at this; omega
        have hs3_w : s3.work stateT = encodeUnaryTape (q + 2) := hL3.2.2.2.1.trans hs2_w
        have hRet3 : ∀ (f1 : SimReg → SimReg),
            (RegProg.seq (.act (stepOne stateT fun r sym ↦ (f1 r, sym, .right)))
              (RegProg.seq (.act (stepOne stateT fun r sym ↦ (r, sym, .right)))
                (.act (stepOne stateT fun r sym ↦ (r, sym, .right))))).Exec
              input (r, s3) (f1 r, s) (1 + (1 + 1)) bound := fun f1 ↦ by
          have hR1 := exec_stepOne_keep stateT (r := r) .right f1 hL3.2.2.2.2.2
            (by rw [hs3_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
          set s4 := s3.apply ((stepOne stateT fun r sym ↦ (f1 r, sym, .right)).toTapeAction r)
          have hs4_p : s4.workPos stateT = (q : ℤ) := by
            have := hR1.2.2.1; rw [hs3_p, HeadMove.toInt_right] at this; omega
          have hR2 := exec_stepOne_keep stateT (r := f1 r) .right (fun r ↦ r) hR1.2.2.2.2.2
            (by rw [hs4_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
          set s5 := s4.apply ((stepOne stateT fun r sym ↦ (r, sym, .right)).toTapeAction (f1 r))
          have hs5_p : s5.workPos stateT = (q : ℤ) + 1 := by
            have := hR2.2.2.1; rw [hs4_p, HeadMove.toInt_right] at this; omega
          have hR3 := exec_stepOne_keep stateT (r := f1 r) .right (fun r ↦ r) hR2.2.2.2.2.2
            (by rw [hs5_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
          set s6 := s5.apply ((stepOne stateT fun r sym ↦ (r, sym, .right)).toTapeAction (f1 r))
          have hs6 : s6 = s := hEqS s6
            (hR3.2.1.trans (hR2.2.1.trans (hR1.2.1.trans (hL3.2.1.trans (hL2.2.1.trans hL1.2.1)))))
            (by rw [hR3.2.2.1, hs5_p, hpos, HeadMove.toInt_right]; omega)
            (hR3.2.2.2.1.trans (hR2.2.2.2.1.trans (hR1.2.2.2.1.trans
              (hL3.2.2.2.1.trans (hL2.2.2.2.1.trans hL1.2.2.2.1)))))
            (((((hL1.2.2.2.2.1.trans hL2.2.2.2.2.1).trans hL3.2.2.2.2.1).trans
              hR1.2.2.2.2.1).trans hR2.2.2.2.2.1).trans hR3.2.2.2.2.1)
          rw [← hs6]; exact hR1.1.seq (hR2.1.seq hR3.1)
        rcases q with _ | q
        · have hsep3 : s3.work stateT (s3.workPos stateT) = some .sep := by
            rw [hs3_w, hs3_p]; rfl
          refine ⟨(1 + ((1 + ((1 + ((1 + (1 + 1)) + 1)) + 1)) + 1)) + 1, ?_, by omega⟩
          have hExec : (checkHaltedState stateT).Exec input (r, s)
              ({ r with halted := true, acc := false }, s)
              ((1 + ((1 + ((1 + ((1 + (1 + 1)) + 1)) + 1)) + 1)) + 1) bound :=
            RegProg.Exec.ite_true hs (by simp [hlive])
              (hL1.1.seq (RegProg.Exec.ite_false hL1.2.2.2.2.2 (by simp [hne1])
                (hL2.1.seq (RegProg.Exec.ite_false hL2.2.2.2.2.2 (by simp [hne2])
                  (hL3.1.seq (RegProg.Exec.ite_true hL3.2.2.2.2.2 (by simp [hsep3])
                    (hRet3 fun r ↦ { r with halted := true, acc := false })))))))
          simpa [hlive] using hExec
        · have hne3 : s3.work stateT (s3.workPos stateT) ≠ some .sep := by
            rw [hs3_w, hs3_p, encodeUnaryTape_of_lt (by omega) (by omega)]; simp
          refine ⟨(1 + ((1 + ((1 + ((1 + (1 + 1)) + 1)) + 1)) + 1)) + 1, ?_, by omega⟩
          have hExec : (checkHaltedState stateT).Exec input (r, s) (r, s)
              ((1 + ((1 + ((1 + ((1 + (1 + 1)) + 1)) + 1)) + 1)) + 1) bound :=
            RegProg.Exec.ite_true hs (by simp [hlive])
              (hL1.1.seq (RegProg.Exec.ite_false hL1.2.2.2.2.2 (by simp [hne1])
                (hL2.1.seq (RegProg.Exec.ite_false hL2.2.2.2.2.2 (by simp [hne2])
                  (hL3.1.seq (RegProg.Exec.ite_false hL3.2.2.2.2.2 (by simp [hne3])
                    (hRet3 fun r ↦ r)))))))
          simpa [hlive, show ¬ q + 1 + 1 + 1 = 1 by omega,
            show ¬ q + 1 + 1 + 1 = 2 by omega] using hExec


end PaperLib.Computability.SchaeferHolantKernel
