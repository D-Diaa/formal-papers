module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Space
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turing Machine History Alphabet, Window Bounds, and Output Summary Monoid

Develops the Turing-machine and combinatorial infrastructure for the $\mathrm{PSPACE}$-hardness
reduction to `dfaIntersection` (Kozen 1977):

* **Visited-cell window bound (`workTapePos_abs_lt_of_runsInSpace`,
  `workTapes_eq_none_of_gt_of_runsInSpace`)**: if every computation prefix of a deterministic
  $k$-tape Turing machine `M` on `x` visits at most `S ≥ 1` work-tape cells, then every
  work-tape head stays strictly inside `(-S, S)` (in particular in `[-S, S]`) and all tape cells
  outside `[-S, S]` remain blank.
* **Four-state output summary monoid (`OutputSummary`)**: summarizes the write-only output tape as
  `empty`, `oneFalse`, `oneTrue`, or `overflow`, characterizing `[true]` exact acceptance.
* **Configuration-history alphabet and blocks (`Header`, `HistSym`, `encBlk`, `hist`)**:
  encodes a configuration `C` whose heads lie in `[-S, S]` into a word of length
  `1 + (x.length + 2) + k * (2 * S + 1)` over the constant-size alphabet `HistSym k Q`, together
  with local transition helpers for header, input-cell, and work-cell automata.

## Main definitions

* `PaperLib.OutputSummary`, `OutputSummary.push`, `OutputSummary.summ`
* `PaperLib.Header`, `PaperLib.HistSym`, `PaperLib.blockLength`, `PaperLib.encBlk`,
  `PaperLib.hist`
* `PaperLib.inputAt`, `PaperLib.nextHdrStateOut`, `PaperLib.nextInputBit`,
  `PaperLib.workLocalAction`, `PaperLib.nextWorkCell`

## Main results

* `PaperLib.workTapePos_abs_lt_of_runsInSpace`, `PaperLib.workTapes_eq_none_of_gt_of_runsInSpace`
* `PaperLib.OutputSummary.summ_append_toList`, `PaperLib.OutputSummary.summ_eq_oneTrue_iff`
* `PaperLib.card_histSym`, `PaperLib.length_encBlk`

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
-/

public section

namespace PaperLib

open Turing Turing.MultiTapeTM Turing.MultiTapeNTM

/-! ### Lemma: Visited-cell space forces heads inside `[-S, S]` -/

private lemma step_workTapePos_abs_le {k : ℕ} {Symbol State : Type*} {x : List Symbol}
    (M : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State x) (i : Fin k) :
    |(M.step cfg).workTapePos i - cfg.workTapePos i| ≤ 1 := by
  cases hq : cfg.state with
  | none =>
    rw [M.step_of_halt hq]
    simp
  | some q =>
    rw [M.step_of_state hq]
    exact workTapePos_apply_le (M.tr q cfg.inputSymbol cfg.workTapeSymbols) cfg i

private noncomputable def prefixMin {k : ℕ} {Symbol State : Type*} {x : List Symbol}
    (M : MultiTapeTM k Symbol State) (x0 : Cfg k Symbol State x) (i : Fin k) : ℕ → ℤ
  | 0 => x0.workTapePos i
  | r + 1 => min (prefixMin M x0 i r) ((M.runFrom x0 (r + 1)).workTapePos i)

private noncomputable def prefixMax {k : ℕ} {Symbol State : Type*} {x : List Symbol}
    (M : MultiTapeTM k Symbol State) (x0 : Cfg k Symbol State x) (i : Fin k) : ℕ → ℤ
  | 0 => x0.workTapePos i
  | r + 1 => max (prefixMax M x0 i r) ((M.runFrom x0 (r + 1)).workTapePos i)

private lemma prefixMin_le_and_le_prefixMax {k : ℕ} {Symbol State : Type*} {x : List Symbol}
    (M : MultiTapeTM k Symbol State) (x0 : Cfg k Symbol State x) (i : Fin k) (r : ℕ) :
    prefixMin M x0 i r ≤ (M.runFrom x0 r).workTapePos i ∧
      (M.runFrom x0 r).workTapePos i ≤ prefixMax M x0 i r ∧
      prefixMin M x0 i r ≤ x0.workTapePos i ∧
      x0.workTapePos i ≤ prefixMax M x0 i r ∧
      ∀ m : ℤ, prefixMin M x0 i r ≤ m → m ≤ prefixMax M x0 i r →
        ∃ s ≤ r, (M.runFrom x0 s).workTapePos i = m := by
  induction r with
  | zero =>
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun m hm1 hm2 => ?_⟩
    exact ⟨0, le_rfl, le_antisymm hm1 hm2⟩
  | succ r ih =>
    rcases ih with ⟨hmin, hmax, h0min, h0max, hinterval⟩
    set z := (M.runFrom x0 r).workTapePos i
    set z' := (M.runFrom x0 (r + 1)).workTapePos i
    have hrun : M.runFrom x0 (r + 1) = M.step (M.runFrom x0 r) :=
      Function.iterate_succ_apply' _ _ _
    have hstep : |z' - z| ≤ 1 := by
      simpa [z, z', hrun] using step_workTapePos_abs_le M (M.runFrom x0 r) i
    refine ⟨min_le_right _ _, le_max_right _ _,
      le_trans (min_le_left _ _) h0min, le_trans h0max (le_max_left _ _), ?_⟩
    intro m hm1 hm2
    change min (prefixMin M x0 i r) z' ≤ m at hm1
    change m ≤ max (prefixMax M x0 i r) z' at hm2
    have hmin' := min_le_iff.mp hm1
    have hmax' := le_max_iff.mp hm2
    have habs := abs_le.mp hstep
    by_cases hmid : prefixMin M x0 i r ≤ m ∧ m ≤ prefixMax M x0 i r
    · obtain ⟨s, hs, hzs⟩ := hinterval m hmid.1 hmid.2
      exact ⟨s, Nat.le_succ_of_le hs, hzs⟩
    · have hmz : m = z' := by omega
      exact ⟨r + 1, le_rfl, hmz.symm⟩

/-- **Visited-cell window bound (head positions)**: if `M` visits at most `S ≥ 1` work-tape
cells on `x`, then at every step `τ` and on every work tape `i`, the head position satisfies
`|(M.runFrom (M.initCfg x) τ).workTapePos i| < S` (and hence lies in `[-S, S]`). -/
theorem workTapePos_abs_lt_of_runsInSpace {k : ℕ} {Symbol State : Type*}
    (M : MultiTapeTM k Symbol State) {x : List Symbol} {S : ℕ}
    (_hS : 1 ≤ S) (hr : M.RunsInSpace x S) (τ : ℕ) (i : Fin k) :
    |(M.runFrom (M.initCfg x) τ).workTapePos i| < (S : ℤ) := by
  let x0 := M.initCfg x
  let p : M.ComputationPath x := ComputationPath.ofDeterministic M x τ
  have hspace : p.space ≤ S := hr p
  have hi_le : p.spaceUsedByTape i ≤ S := by
    have hmem : p.spaceUsedByTape i ≤ ∑ j : Fin k, p.spaceUsedByTape j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hmem.trans hspace
  obtain ⟨hmin, hmax, h0min, h0max, hinterval⟩ := prefixMin_le_and_le_prefixMax M x0 i τ
  have hx0 : x0.workTapePos i = 0 := rfl
  rw [hx0] at h0min h0max
  have hsub : Finset.Icc (prefixMin M x0 i τ) (prefixMax M x0 i τ) ⊆
      RunPath.visitedByTapeHead p.toRunPath i := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨s, hs, hzs⟩ := hinterval m hm.1 hm.2
    rw [RunPath.mem_visitedByTapeHead]
    refine ⟨p.toRunPath ⟨s, Nat.lt_succ_of_le hs⟩, ⟨⟨s, Nat.lt_succ_of_le hs⟩, rfl⟩, ?_⟩
    have hp_eq : p.toRunPath ⟨s, Nat.lt_succ_of_le hs⟩ = M.runFrom x0 s :=
      M.runPath_apply_eq_runFrom p.toRunPath ⟨s, Nat.lt_succ_of_le hs⟩
    simpa [hp_eq] using hzs
  have hcard : (Finset.Icc (prefixMin M x0 i τ) (prefixMax M x0 i τ)).card ≤ S :=
    (Finset.card_le_card hsub).trans hi_le
  rw [Int.card_Icc] at hcard
  have hle_diff : prefixMax M x0 i τ - prefixMin M x0 i τ + 1 ≤ (S : ℤ) := by omega
  change |(M.runFrom x0 τ).workTapePos i| < (S : ℤ)
  rw [abs_lt]
  omega

/-- **Visited-cell window bound (blank exterior)**: under `M.RunsInSpace x S` with `S ≥ 1`,
every work-tape cell outside `[-S, S]` remains blank (`none`) at all steps `τ`. -/
theorem workTapes_eq_none_of_gt_of_runsInSpace {k : ℕ} {Symbol State : Type*}
    (M : MultiTapeTM k Symbol State) {x : List Symbol} {S : ℕ}
    (hS : 1 ≤ S) (hr : M.RunsInSpace x S) (τ : ℕ) (i : Fin k) {z : ℤ}
    (hz : (S : ℤ) < |z|) :
    (M.runFrom (M.initCfg x) τ).workTapes i z = none := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    have hpos : |(M.runFrom (M.initCfg x) τ).workTapePos i| < (S : ℤ) :=
      workTapePos_abs_lt_of_runsInSpace M hS hr τ i
    have hne : (M.runFrom (M.initCfg x) τ).workTapePos i ≠ z := by
      intro heq
      rw [heq] at hpos
      exact (lt_asymm hpos hz).elim
    have hstep : M.runFrom (M.initCfg x) (τ + 1) = M.step (M.runFrom (M.initCfg x) τ) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    cases hq : (M.runFrom (M.initCfg x) τ).state with
    | none =>
      rw [M.step_of_halt hq]
      exact ih
    | some q =>
      rw [M.step_workTapes_of_state hq i]
      cases hw : ((M.tr q (M.runFrom (M.initCfg x) τ).inputSymbol
          (M.runFrom (M.initCfg x) τ).workTapeSymbols).workTapes i).1 with
      | none => dsimp only; exact ih
      | some s => dsimp only; rw [Function.update_of_ne hne.symm]; exact ih

/-! ### Lemma: Four-state output summary monoid -/

/-- Four-element monoid summarizing the write-only Boolean output tape. -/
inductive OutputSummary where
  /-- Empty output `[]`. -/
  | empty
  /-- Single bit `[false]`. -/
  | oneFalse
  /-- Single bit `[true]`. -/
  | oneTrue
  /-- Two or more output bits (`length ≥ 2`). -/
  | overflow
  deriving DecidableEq, Repr

namespace OutputSummary

instance : Fintype OutputSummary where
  elems := {.empty, .oneFalse, .oneTrue, .overflow}
  complete x := by cases x <;> simp

@[simp]
theorem card_eq_four : Fintype.card OutputSummary = 4 := by decide

/-- Update an output summary upon appending an optional output symbol. -/
@[expose] def push (o : OutputSummary) : Option Bool → OutputSummary
  | none => o
  | some b =>
    match o with
    | .empty => if b then .oneTrue else .oneFalse
    | _ => .overflow

/-- Summary of a list of emitted Booleans. -/
@[expose] def summ (w : List Bool) : OutputSummary :=
  w.foldl (fun o b => o.push (some b)) .empty

@[simp]
theorem summ_nil : summ [] = .empty := rfl

theorem summ_append_toList (w : List Bool) (σ : Option Bool) :
    summ (w ++ σ.toList) = (summ w).push σ := by
  cases σ with
  | none => simp [push]
  | some b => simp [summ, List.foldl_append]

private lemma foldl_push_overflow (l : List Bool) :
    l.foldl (fun (o : OutputSummary) b => o.push (some b)) OutputSummary.overflow =
      OutputSummary.overflow := by
  induction l with
  | nil => rfl
  | cons _ l ih => simpa [List.foldl_cons, push] using ih

private lemma summ_eq_overflow_of_two_le {w : List Bool} (hw : 2 ≤ w.length) :
    summ w = .overflow := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      have h2 : (OutputSummary.empty.push (some a)).push (some b) = .overflow := by
        cases a <;> cases b <;> rfl
      simp only [summ, List.foldl_cons, h2, foldl_push_overflow]

theorem summ_eq_oneTrue_iff (w : List Bool) : summ w = .oneTrue ↔ w = [true] := by
  cases w with
  | nil => simp [summ]
  | cons a w =>
    cases w with
    | nil => cases a <;> simp [summ, push]
    | cons b w =>
      have h := summ_eq_overflow_of_two_le (w := a :: b :: w) (by simp)
      simp [h]

end OutputSummary

/-! ### Configuration-history alphabet, blocks, and local step semantics -/

/-- Header symbol of a Turing-machine configuration block. -/
@[ext]
structure Header (k : ℕ) (Q : Type) where
  /-- Control state (`none` when halted). -/
  state : Option Q
  /-- Symbol currently under the input head. -/
  inSym : Option Bool
  /-- Symbols currently under the `k` work-tape heads. -/
  workSyms : Fin k → Option Bool
  /-- Output-tape summary. -/
  outSumm : OutputSummary
  deriving DecidableEq

instance (k : ℕ) (Q : Type) [Fintype Q] : Fintype (Header k Q) :=
  Fintype.ofEquiv
    (Option Q × Option Bool × (Fin k → Option Bool) × OutputSummary)
    { toFun := fun ⟨s, i, w, o⟩ => ⟨s, i, w, o⟩
      invFun := fun h => (h.state, h.inSym, h.workSyms, h.outSumm)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

theorem card_header (k : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Header k Q) = (Fintype.card Q + 1) * 3 ^ (k + 1) * 4 := by
  have heq : Fintype.card (Header k Q) =
      Fintype.card (Option Q × Option Bool × (Fin k → Option Bool) × OutputSummary) :=
    Fintype.card_congr
      { toFun := fun h => (h.state, h.inSym, h.workSyms, h.outSumm)
        invFun := fun ⟨s, i, w, o⟩ => ⟨s, i, w, o⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [heq, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_option,
    Fintype.card_option, Fintype.card_bool, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
    Fintype.card_option, Fintype.card_bool, OutputSummary.card_eq_four]
  ring

/-- Common finite history alphabet `Σ = {#, $} ⊔ H ⊔ Bool ⊔ (Option Bool × Bool)`. -/
inductive HistSym (k : ℕ) (Q : Type) where
  /-- Block delimiter `#`. -/
  | hash
  /-- End-of-history marker `$`. -/
  | dollar
  /-- Configuration header `h ∈ H`. -/
  | hdr (h : Header k Q)
  /-- Input-head indicator bit `b ∈ Bool`. -/
  | inBit (b : Bool)
  /-- Work-tape cell `(sym, hd) ∈ Option Bool × Bool`. -/
  | workCell (sym : Option Bool) (hd : Bool)
  deriving DecidableEq

instance (k : ℕ) (Q : Type) [Fintype Q] : Fintype (HistSym k Q) :=
  Fintype.ofEquiv
    (Unit ⊕ Unit ⊕ Header k Q ⊕ Bool ⊕ (Option Bool × Bool))
    { toFun
        | .inl () => .hash
        | .inr (.inl ()) => .dollar
        | .inr (.inr (.inl h)) => .hdr h
        | .inr (.inr (.inr (.inl b))) => .inBit b
        | .inr (.inr (.inr (.inr (s, hd)))) => .workCell s hd
      invFun
        | .hash => .inl ()
        | .dollar => .inr (.inl ())
        | .hdr h => .inr (.inr (.inl h))
        | .inBit b => .inr (.inr (.inr (.inl b)))
        | .workCell s hd => .inr (.inr (.inr (.inr (s, hd))))
      left_inv x := by rcases x with _ | _ | h | b | ⟨s, hd⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

theorem card_histSym (k : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (HistSym k Q) = 2 + (Fintype.card Q + 1) * 3 ^ (k + 1) * 4 + 2 + 6 := by
  have heq : Fintype.card (HistSym k Q) =
      Fintype.card (Unit ⊕ Unit ⊕ Header k Q ⊕ Bool ⊕ (Option Bool × Bool)) :=
    Fintype.card_congr
      { toFun
          | .hash => .inl ()
          | .dollar => .inr (.inl ())
          | .hdr h => .inr (.inr (.inl h))
          | .inBit b => .inr (.inr (.inr (.inl b)))
          | .workCell s hd => .inr (.inr (.inr (.inr (s, hd))))
        invFun
          | .inl () => .hash
          | .inr (.inl ()) => .dollar
          | .inr (.inr (.inl h)) => .hdr h
          | .inr (.inr (.inr (.inl b))) => .inBit b
          | .inr (.inr (.inr (.inr (s, hd)))) => .workCell s hd
        left_inv x := by cases x <;> rfl
        right_inv x := by rcases x with _ | _ | h | b | ⟨s, hd⟩ <;> rfl }
  rw [heq, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_bool, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, card_header]
  ring

/-- Expected input tape symbol at position `j ∈ {0, ..., x.length + 1}`. -/
@[expose] def inputAt (x : List Bool) (j : ℕ) : Option Bool :=
  if j = 0 then none
  else if h : j - 1 < x.length then some x[j - 1]
  else none

theorem inputAt_eq (x : List Bool) (j : ℕ) :
    inputAt x j = if j = 0 then none else if h : j - 1 < x.length then some x[j - 1] else none :=
  rfl

theorem inputAt_of_zero (x : List Bool) : inputAt x 0 = none := rfl

theorem inputAt_of_lt (x : List Bool) {j : ℕ} (hj0 : j ≠ 0) (hj : j - 1 < x.length) :
    inputAt x j = some x[j - 1] := by
  simp [inputAt, hj0, hj]

theorem inputAt_of_ge (x : List Bool) {j : ℕ} (hj : x.length ≤ j - 1) :
    inputAt x j = none := by
  by_cases h0 : j = 0
  · simp [inputAt, h0]
  · simp [inputAt, h0, Nat.not_lt.mpr hj]

theorem inputSymbol_eq_inputAt {k : ℕ} {State : Type*} {x : List Bool}
    (cfg : Cfg k Bool State x) :
    cfg.inputSymbol = inputAt x cfg.inputPos.val := by
  by_cases h0 : cfg.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), inputAt]
    simp [h0]
  · by_cases h1 : cfg.inputPos.val = x.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), inputAt]
      simp [h1]
    · have hlt : cfg.inputPos.val - 1 < x.length := by have := cfg.inputPos.isLt; omega
      have hpos : cfg.inputPos.val = 1 + (cfg.inputPos.val - 1) := by omega
      rw [inputSymbolInner (cfg.inputPos.val - 1) hpos hlt, inputAt]
      simp [h0, hlt]

/-- Block length `1 + (n + 2) + k * (2 * S + 1)`. -/
@[expose] def blockLength (n k S : ℕ) : ℕ :=
  1 + (n + 2) + k * (2 * S + 1)

theorem blockLength_eq (n k S : ℕ) :
    blockLength n k S = 1 + (n + 2) + k * (2 * S + 1) := rfl

/-- Header extracted from a configuration `cfg`. -/
@[expose] def cfgHeader {k : ℕ} {Q : Type} {x : List Bool} (cfg : Cfg k Bool Q x) :
    Header k Q :=
  ⟨cfg.state, cfg.inputSymbol, cfg.workTapeSymbols, OutputSummary.summ cfg.output⟩

theorem cfgHeader_eq {k : ℕ} {Q : Type} {x : List Bool} (cfg : Cfg k Bool Q x) :
    cfgHeader cfg =
      ⟨cfg.state, cfg.inputSymbol, cfg.workTapeSymbols, OutputSummary.summ cfg.output⟩ :=
  rfl

@[simp]
theorem cfgHeader_state {k : ℕ} {Q : Type} {x : List Bool} (cfg : Cfg k Bool Q x) :
    (cfgHeader cfg).state = cfg.state := rfl

@[simp]
theorem cfgHeader_inSym {k : ℕ} {Q : Type} {x : List Bool} (cfg : Cfg k Bool Q x) :
    (cfgHeader cfg).inSym = cfg.inputSymbol := rfl

@[simp]
theorem cfgHeader_workSyms {k : ℕ} {Q : Type} {x : List Bool} (cfg : Cfg k Bool Q x) :
    (cfgHeader cfg).workSyms = cfg.workTapeSymbols := rfl

@[simp]
theorem cfgHeader_outSumm {k : ℕ} {Q : Type} {x : List Bool} (cfg : Cfg k Bool Q x) :
    (cfgHeader cfg).outSumm = OutputSummary.summ cfg.output := rfl

/-- Encoded configuration block `encBlk(cfg) ∈ (HistSym k Q)*`. -/
@[expose] def encBlk {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ) (cfg : Cfg k Bool Q x) :
    List (HistSym k Q) :=
  [HistSym.hdr (cfgHeader cfg)] ++
    ((List.range (x.length + 2)).map fun j => HistSym.inBit (decide (cfg.inputPos.val = j))) ++
    ((List.finRange k).flatMap fun i =>
      (List.range (2 * S + 1)).map fun (u : ℕ) =>
        HistSym.workCell (cfg.workTapes i ((u : ℤ) - S))
          (decide (cfg.workTapePos i = (u : ℤ) - S)))

theorem encBlk_eq {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ) (cfg : Cfg k Bool Q x) :
    encBlk S cfg =
      [HistSym.hdr (cfgHeader cfg)] ++
        ((List.range (x.length + 2)).map fun j => HistSym.inBit (decide (cfg.inputPos.val = j))) ++
        ((List.finRange k).flatMap fun i =>
          (List.range (2 * S + 1)).map fun (u : ℕ) =>
            HistSym.workCell (cfg.workTapes i ((u : ℤ) - S))
              (decide (cfg.workTapePos i = (u : ℤ) - S))) := rfl

theorem length_encBlk {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ) (cfg : Cfg k Bool Q x) :
    (encBlk S cfg).length = blockLength x.length k S := by
  unfold encBlk blockLength
  rw [List.length_append, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const',
    List.sum_replicate, List.length_finRange, Nat.nsmul_eq_mul]

/-- Configuration history word `# B_0 # B_1 # ... # B_m # $`. -/
@[expose] def hist {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ)
    (cfgs : List (Cfg k Bool Q x)) : List (HistSym k Q) :=
  [HistSym.hash] ++ cfgs.flatMap (fun cfg => encBlk S cfg ++ [HistSym.hash]) ++ [HistSym.dollar]

theorem hist_eq {k : ℕ} {Q : Type} {x : List Bool} (S : ℕ) (cfgs : List (Cfg k Bool Q x)) :
    hist S cfgs =
      [HistSym.hash] ++ cfgs.flatMap (fun cfg => encBlk S cfg ++ [HistSym.hash]) ++
        [HistSym.dollar] :=
  rfl

/-! ### Local transition helpers for header, input-cell, and work-cell checkers -/

/-- Expected `(state, outSumm)` of the next configuration given current header `h`. -/
@[expose] noncomputable def nextHdrStateOut {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (h : Header k Q) : Option Q × OutputSummary :=
  match h.state with
  | none => (none, h.outSumm)
  | some q =>
    let α := M.tr q h.inSym h.workSyms
    (α.state, h.outSumm.push α.output)

theorem nextHdrStateOut_step {k : ℕ} {Q : Type} {x : List Bool}
    (M : MultiTapeTM k Bool Q) (cfg : Cfg k Bool Q x) :
    nextHdrStateOut M (cfgHeader cfg) =
      ((M.step cfg).state, OutputSummary.summ (M.step cfg).output) := by
  cases hq : cfg.state with
  | none =>
    rw [M.step_of_halt hq]
    simp [nextHdrStateOut, cfgHeader, hq]
  | some q =>
    rw [M.step_of_state hq]
    simp [nextHdrStateOut, cfgHeader, hq, Action.apply, OutputSummary.summ_append_toList]

/-- Effective input-head movement direction
(`0` = stay/halted, `1` = right `+1`, `2` = left `-1`). -/
@[expose] noncomputable def moveInputDir {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (h : Header k Q) : Fin 3 :=
  match h.state with
  | none => 0
  | some q =>
    match (M.tr q h.inSym h.workSyms).inputTape with
    | .zero => 0
    | .pos => 1
    | .neg => 2

/-- Clamped local input-head update rule at index `j` over `{0, ..., n + 1}`. -/
@[expose] def nextInputBit (n j : ℕ) (dir : Fin 3) (bPrev bCur bNext : Bool) : Bool :=
  match dir with
  | 0 => bCur
  | 1 =>
    if j = 0 then false
    else if j = n + 1 then bPrev || bCur
    else bPrev
  | 2 =>
    if j = n + 1 then false
    else if j = 0 then bCur || bNext
    else bNext

theorem nextInputBit_eq (n j : ℕ) (dir : Fin 3) (bPrev bCur bNext : Bool) :
    nextInputBit n j dir bPrev bCur bNext =
      match dir with
      | 0 => bCur
      | 1 => if j = 0 then false else if j = n + 1 then bPrev || bCur else bPrev
      | 2 => if j = n + 1 then false else if j = 0 then bCur || bNext else bNext := rfl

@[simp]
theorem nextInputBit_zero (n j : ℕ) (bPrev bCur bNext : Bool) :
    nextInputBit n j 0 bPrev bCur bNext = bCur := rfl

@[simp]
theorem nextInputBit_one (n j : ℕ) (bPrev bCur bNext : Bool) :
    nextInputBit n j 1 bPrev bCur bNext =
      if j = 0 then false else if j = n + 1 then bPrev || bCur else bPrev := rfl

@[simp]
theorem nextInputBit_two (n j : ℕ) (bPrev bCur bNext : Bool) :
    nextInputBit n j 2 bPrev bCur bNext =
      if j = n + 1 then false else if j = 0 then bCur || bNext else bNext := rfl

theorem nextInputBit_step {k : ℕ} {Q : Type} {x : List Bool} (M : MultiTapeTM k Bool Q)
    (cfg : Cfg k Bool Q x) {j : ℕ} (hj : j ≤ x.length + 1) :
    nextInputBit x.length j (moveInputDir M (cfgHeader cfg))
        (if j = 0 then false else decide (cfg.inputPos.val = j - 1))
        (decide (cfg.inputPos.val = j))
        (if j = x.length + 1 then false else decide (cfg.inputPos.val = j + 1)) =
      decide ((M.step cfg).inputPos.val = j) := by
  cases hq : cfg.state with
  | none =>
    rw [M.step_of_halt hq]
    simp [nextInputBit, moveInputDir, cfgHeader, hq]
  | some q =>
    rw [M.step_inputPos_of_state hq]
    have hlt := cfg.inputPos.isLt
    cases hm : (M.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape with
    | zero => simp [moveInputDir, cfgHeader, hq, hm, nextInputBit, moveInputPos_zero]
    | pos =>
      have hv := val_moveInputPos_eq cfg.inputPos .pos
      have hcast : (SignType.pos.cast : ℤ) = 1 := rfl
      rw [hcast] at hv
      set p := cfg.inputPos.val
      set mv := (moveInputPos cfg.inputPos .pos).val
      have hmv : mv = min (x.length + 1) (p + 1) := by zify; omega
      simp only [moveInputDir, cfgHeader, hq, hm, nextInputBit]
      apply Bool.eq_iff_iff.mpr
      by_cases hj0 : j = 0
      · subst hj0; simp; omega
      · by_cases hj1 : j = x.length + 1
        · subst hj1; simp; omega
        · simp [hj0, hj1]; omega
    | neg =>
      have hv := val_moveInputPos_eq cfg.inputPos .neg
      have hcast : (SignType.neg.cast : ℤ) = -1 := rfl
      rw [hcast] at hv
      set p := cfg.inputPos.val
      set mv := (moveInputPos cfg.inputPos .neg).val
      have hmv : mv = p - 1 := by zify; omega
      simp only [moveInputDir, cfgHeader, hq, hm, nextInputBit]
      apply Bool.eq_iff_iff.mpr
      by_cases hj1 : j = x.length + 1
      · subst hj1; simp; omega
      · by_cases hj0 : j = 0
        · subst hj0; simp; omega
        · simp [hj0, hj1]; omega

/-- Tape-`i` local action extracted from header `h`:
`none` when halted, or `some (writeOpt, dir)`. -/
@[expose] noncomputable def workLocalAction {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (h : Header k Q) : Option (Option (Option Bool) × SignType) :=
  match h.state with
  | none => none
  | some q => some ((M.tr q h.inSym h.workSyms).workTapes i)

/-- Local work-cell update rule at window index `0 ≤ u < W` from current cell `(sym, hd)` and
neighboring head bits `hdPrev`, `hdNext`. -/
@[expose] def nextWorkCell (act : Option (Option (Option Bool) × SignType))
    (sym : Option Bool) (hdPrev hd hdNext : Bool) : Option Bool × Bool :=
  match act with
  | none => (sym, hd)
  | some (w, m) =>
    let sym' :=
      if hd then
        match w with
        | none => sym
        | some s => s
      else sym
    let hd' :=
      match m with
      | .zero => hd
      | .pos => hdPrev
      | .neg => hdNext
    (sym', hd')

theorem nextWorkCell_step {k : ℕ} {Q : Type} {x : List Bool} (M : MultiTapeTM k Bool Q)
    (cfg : Cfg k Bool Q x) (S : ℕ) (i : Fin k) (hpos : |(cfg.workTapePos i)| ≤ (S : ℤ))
    {u : ℕ} (hu : u < 2 * S + 1) :
    nextWorkCell (workLocalAction M i (cfgHeader cfg))
        (cfg.workTapes i ((u : ℤ) - S))
        (if u = 0 then false else decide (cfg.workTapePos i = ((u - 1 : ℕ) : ℤ) - S))
        (decide (cfg.workTapePos i = (u : ℤ) - S))
        (if u + 1 = 2 * S + 1 then false else decide (cfg.workTapePos i = ((u + 1 : ℕ) : ℤ) - S)) =
      ((M.step cfg).workTapes i ((u : ℤ) - S),
        decide ((M.step cfg).workTapePos i = (u : ℤ) - S)) := by
  cases hq : cfg.state with
  | none =>
    rw [M.step_of_halt hq]
    simp [nextWorkCell, workLocalAction, cfgHeader, hq]
  | some q =>
    rw [M.step_workTapes_of_state hq i, M.step_workTapePos_of_state hq i]
    simp only [workLocalAction, cfgHeader, hq, nextWorkCell]
    refine Prod.ext ?_ ?_
    · dsimp only
      cases hw : ((M.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 with
      | none => simp
      | some s =>
        by_cases heq : cfg.workTapePos i = (u : ℤ) - S
        · simp [heq]
        · simp [heq, Function.update_of_ne (Ne.symm heq)]
    · dsimp only
      cases hm : ((M.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2 with
      | zero => simp
      | pos =>
        have hcast : (SignType.pos.cast : ℤ) = 1 := rfl
        rw [hcast]
        apply Bool.eq_iff_iff.mpr
        have h12 := abs_le.mp hpos
        by_cases hu0 : u = 0
        · subst hu0
          simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, false_iff, Nat.cast_zero]
          omega
        · simp only [hu0, ↓reduceIte, decide_eq_true_eq]
          omega
      | neg =>
        have hcast : (SignType.neg.cast : ℤ) = -1 := rfl
        rw [hcast]
        apply Bool.eq_iff_iff.mpr
        have h12 := abs_le.mp hpos
        by_cases hu1 : u + 1 = 2 * S + 1
        · simp only [hu1, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, false_iff]
          have hu_eq : (u : ℤ) = 2 * S := by exact_mod_cast (by omega : u = 2 * S)
          omega
        · simp only [hu1, ↓reduceIte, decide_eq_true_eq]
          omega

end PaperLib
