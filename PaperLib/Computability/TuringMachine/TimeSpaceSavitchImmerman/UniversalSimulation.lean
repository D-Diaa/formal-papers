module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.TapeNormalization

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix Binary Coding and Clocked Universal Evaluation of `NormTM1`

Formalization under standard Lean axioms of canonical prefix binary coding (`encodeNormTM1`,
`decodeNormTM1`) for normalized single-tape binary Turing machines (`NormTM1`), together with
typed step/run evaluators (`normTM1UnivEvalInSpace`, `normTM1UnivEvalInTime`) and finite-window
raw tuple-table evaluators (`normTM1RawEvalSpaceBool`, `normTM1RawEvalTimeBool`).

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.encodeNormTM1`,
  `PaperLib.Computability.SchaeferHolantKernel.decodeNormTM1`: canonical prefix-free binary coding
  for normalized single-work-tape machines.
- `PaperLib.Computability.SchaeferHolantKernel.normTM1UnivEvalInTime`,
  `PaperLib.Computability.SchaeferHolantKernel.normTM1UnivEvalInSpace`: clocked typed universal
  evaluators.
- `PaperLib.Computability.SchaeferHolantKernel.normTM1RawEvalTimeBool`,
  `PaperLib.Computability.SchaeferHolantKernel.normTM1RawEvalSpaceBool`: finite-window raw
  evaluators.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.decodeNormTM1_encodeNormTM1`,
  `PaperLib.Computability.SchaeferHolantKernel.encodeNormTM1_prefixFree`: prefix-free
  round-trip and injectivity of `encodeNormTM1`.
- `PaperLib.Computability.SchaeferHolantKernel.normTM1RawEvalSpaceBool_eq`,
  `PaperLib.Computability.SchaeferHolantKernel.normTM1RawEvalTimeBool_eq`: equivalence of raw
  windowed evaluation and typed acceptance/rejection.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 3, ISBN 978-0-521-42426-4.
- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Binary Prefix Coding of `NormTM1` and Universal Simulation -/

/-- Exact unary-delimited binary coding of natural numbers: `n` `true` bits followed by a `false`
delimiter. -/
@[expose] def encodeUnaryPref (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Definitional expansion of `encodeUnaryPref`. -/
lemma encodeUnaryPref_def (n : ℕ) :
    encodeUnaryPref n = List.replicate n true ++ [false] := rfl

/-- Length of `encodeUnaryPref n` equals `n + 1`. -/
@[simp, grind =] lemma length_encodeUnaryPref (n : ℕ) :
    (encodeUnaryPref n).length = n + 1 := by
  simp [encodeUnaryPref]

/-- Prefix decoding of `encodeUnaryPref n ++ rest` recovers `(n, rest)`. -/
def decodeUnaryPref : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decodeUnaryPref rest).map fun p ↦ (p.1 + 1, p.2)

/-- Exact prefix round-trip for `decodeUnaryPref (encodeUnaryPref n ++ rest)`. -/
@[simp, grind =] theorem decodeUnaryPref_encode (n : ℕ) (rest : List Bool) :
    decodeUnaryPref (encodeUnaryPref n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [encodeUnaryPref, decodeUnaryPref]
  | succ n ih =>
    simpa [encodeUnaryPref, List.replicate_succ, List.cons_append, decodeUnaryPref] using ih

/-- Binary coding of `Option Bool` (`none ↦ [false]`, `some false ↦ [true, false]`,
`some true ↦ [true, true]`). -/
@[expose] def encodeOptBool : Option Bool → List Bool
  | none => [false]
  | some false => [true, false]
  | some true => [true, true]

/-- Two-bit coding of `HeadMove` (`left ↦ [false, false]`, `stay ↦ [false, true]`,
`right ↦ [true, false]`). -/
@[expose] def encodeHeadMove : HeadMove → List Bool
  | .left => [false, false]
  | .stay => [false, true]
  | .right => [true, false]

/-- Exact prefix decoder for `encodeOptBool`. -/
def decodeOptBool : List Bool → Option (Option Bool × List Bool)
  | false :: rest => some (none, rest)
  | true :: false :: rest => some (some false, rest)
  | true :: true :: rest => some (some true, rest)
  | _ => none

/-- Exact prefix decoder for `encodeHeadMove`. -/
def decodeHeadMove : List Bool → Option (HeadMove × List Bool)
  | false :: false :: rest => some (.left, rest)
  | false :: true :: rest => some (.stay, rest)
  | true :: false :: rest => some (.right, rest)
  | _ => none

@[simp, grind =] lemma decodeOptBool_encode (b : Option Bool) (rest : List Bool) :
    decodeOptBool (encodeOptBool b ++ rest) = some (b, rest) := by
  rcases b with _ | (_ | _) <;> rfl

@[simp, grind =] lemma decodeHeadMove_encode (d : HeadMove) (rest : List Bool) :
    decodeHeadMove (encodeHeadMove d ++ rest) = some (d, rest) := by
  cases d <;> rfl

/-- Bounded state index coding as a unary prefix of length `q + 1`. -/
@[expose] def encodeStateIdx (n : ℕ) (q : Fin (n + 3)) : List Bool :=
  encodeUnaryPref q.val

/-- Encode one transition table entry of a `NormTM1` machine. -/
@[expose] def encodeTransitionEntry (n : ℕ)
    (out : Fin (n + 3) × Option Bool × HeadMove × HeadMove) : List Bool :=
  encodeStateIdx n out.1 ++ encodeOptBool out.2.1 ++
    encodeHeadMove out.2.2.1 ++ encodeHeadMove out.2.2.2

/-- Prefix-decode one transition table entry of a `NormTM1` machine with `n` auxiliary states. -/
def decodeTransitionEntry (n : ℕ) (xs : List Bool) :
    Option ((Fin (n + 3) × Option Bool × HeadMove × HeadMove) × List Bool) :=
  match decodeUnaryPref xs with
  | none => none
  | some (qVal, r₁) =>
    if hq : qVal < n + 3 then
      match decodeOptBool r₁ with
      | none => none
      | some (w', r₂) =>
        match decodeHeadMove r₂ with
        | none => none
        | some (dIn, r₃) =>
          match decodeHeadMove r₃ with
          | none => none
          | some (dW, r₄) => some ((⟨qVal, hq⟩, w', dIn, dW), r₄)
    else none

@[simp, grind =] lemma decodeTransitionEntry_encode (n : ℕ)
    (out : Fin (n + 3) × Option Bool × HeadMove × HeadMove) (rest : List Bool) :
    decodeTransitionEntry n (encodeTransitionEntry n out ++ rest) = some (out, rest) := by
  simp [encodeTransitionEntry, decodeTransitionEntry, encodeStateIdx,
    List.append_assoc, out.1.isLt]

private def allOptBools : List (Option Bool) := [none, some false, some true]

private def optBoolToNat : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private lemma optBoolToNat_lt (o : Option Bool) : optBoolToNat o < 3 := by
  rcases o with _ | (_ | _) <;> simp [optBoolToNat]

private def encodeListEntries (n : ℕ)
    (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) : List Bool :=
  entries.flatMap (encodeTransitionEntry n)

private def decodeListEntries (n : ℕ) :
    ℕ → List Bool → Option (List (Fin (n + 3) × Option Bool × HeadMove × HeadMove) × List Bool)
  | 0, xs => some ([], xs)
  | m + 1, xs =>
    match decodeTransitionEntry n xs with
    | none => none
    | some (e, rest) =>
      (decodeListEntries n m rest).map fun p ↦ (e :: p.1, p.2)

private lemma decodeListEntries_encode (n : ℕ)
    (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) (rest : List Bool) :
    decodeListEntries n entries.length (encodeListEntries n entries ++ rest) =
      some (entries, rest) := by
  induction entries with
  | nil => simp [encodeListEntries, decodeListEntries]
  | cons e es ih =>
    simp only [List.length_cons, encodeListEntries, List.flatMap_cons, List.append_assoc,
      decodeListEntries, decodeTransitionEntry_encode]
    change (decodeListEntries n es.length (encodeListEntries n es ++ rest)).map
      (fun p ↦ (e :: p.1, p.2)) = _
    rw [ih]; rfl

private def normTM1KeyPairs (n : ℕ) : List (Fin (n + 3) × Option Bool × Option Bool) :=
  (List.finRange (n + 3)).flatMap fun q ↦
    allOptBools.flatMap fun a ↦
      allOptBools.map fun w ↦ (q, a, w)

private def normTM1Entries (N : NormTM1) :
    List (Fin (N.numStates + 3) × Option Bool × HeadMove × HeadMove) :=
  (normTM1KeyPairs N.numStates).map fun ⟨q, a, w⟩ ↦ N.δ q a w

private lemma length_normTM1Entries (N : NormTM1) :
    (normTM1Entries N).length = (N.numStates + 3) * 9 := by
  simp [normTM1Entries, normTM1KeyPairs, List.length_flatMap, allOptBools]

private lemma normTM1KeyPairs_getElem? (n : ℕ) (q : Fin (n + 3)) (a w : Option Bool) :
    (normTM1KeyPairs n)[q.val * 9 + optBoolToNat a * 3 + optBoolToNat w]? = some (q, a, w) := by
  have hsplit : ∀ (m j : ℕ) (hj : j < m) (x y : Option Bool),
      ((List.finRange m).flatMap fun r ↦
        allOptBools.flatMap fun a' ↦ allOptBools.map fun w' ↦ (r, a', w'))[
          j * 9 + optBoolToNat x * 3 + optBoolToNat y]? =
      some (⟨j, hj⟩, x, y) := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj x y
      rw [List.finRange_succ, List.flatMap_cons]
      by_cases hj0 : j = 0
      · subst hj0
        have hlt : optBoolToNat x * 3 + optBoolToNat y < 9 := by
          have := optBoolToNat_lt x; have := optBoolToNat_lt y; omega
        rw [List.getElem?_append_left (by
          simp only [allOptBools, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append, List.length_map, List.length_cons, List.length_nil]
          omega)]
        rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
          simp [allOptBools, optBoolToNat]
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hpref : (allOptBools.flatMap fun a' ↦
            allOptBools.map fun w' ↦ ((0 : Fin (m + 1)), a', w')).length = 9 := by
          simp [allOptBools]
        have hidx : 9 ≤ (j' + 1) * 9 + optBoolToNat x * 3 + optBoolToNat y := by omega
        rw [List.getElem?_append_right (by rw [hpref]; exact hidx), hpref]
        have hmap2 : ((List.finRange m).map Fin.succ).flatMap (fun r ↦
              allOptBools.flatMap fun a' ↦ allOptBools.map fun w' ↦ (r, a', w')) =
            ((List.finRange m).flatMap fun r ↦
              allOptBools.flatMap fun a' ↦ allOptBools.map fun w' ↦ (r, a', w')).map
                fun p ↦ (p.1.succ, p.2) := by
          clear * -
          induction List.finRange m with
          | nil => rfl
          | cons hd tl iht =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append, ← iht]; congr 1
        rw [hmap2, show (j' + 1) * 9 + optBoolToNat x * 3 + optBoolToNat y - 9 =
          j' * 9 + optBoolToNat x * 3 + optBoolToNat y by omega, List.getElem?_map,
          ih j' (by omega) x y]
        rfl
  exact hsplit (n + 3) q.val q.isLt a w

/-- Prefix-free canonical binary code of a normalized single-tape binary Turing machine
`N : NormTM1`, serializing `N.numStates` followed by all `9 * (N.numStates + 3)` transition
entries in deterministic row-major order. -/
def encodeNormTM1 (N : NormTM1) : List Bool :=
  encodeUnaryPref N.numStates ++ encodeListEntries N.numStates (normTM1Entries N)

/-- Explicit row-major expansion of `encodeNormTM1`. -/
lemma encodeNormTM1_eq_flatMap (N : NormTM1) :
    encodeNormTM1 N = encodeUnaryPref N.numStates ++
      (((List.finRange (N.numStates + 3)).flatMap fun q ↦
        ([none, some false, some true] : List (Option Bool)).flatMap fun a ↦
          ([none, some false, some true] : List (Option Bool)).map fun w ↦ (q, a, w)).map
        fun ⟨q, a, w⟩ ↦ N.δ q a w).flatMap (encodeTransitionEntry N.numStates) := by rfl

private lemma encodeNormTM1_priv (N : NormTM1) :
    encodeNormTM1 N =
      encodeUnaryPref N.numStates ++ encodeListEntries N.numStates (normTM1Entries N) := rfl

private def buildDeltaFromEntries (n : ℕ)
    (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) :
    Fin (n + 3) → Option Bool → Option Bool →
      Fin (n + 3) × Option Bool × HeadMove × HeadMove :=
  fun q a w ↦ entries.getD (q.val * 9 + optBoolToNat a * 3 + optBoolToNat w) (0, none, .stay, .stay)

private lemma buildDeltaFromEntries_normTM1 (N : NormTM1) :
    buildDeltaFromEntries N.numStates (normTM1Entries N) = N.δ := by
  funext q a w
  dsimp only [buildDeltaFromEntries, normTM1Entries]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, normTM1KeyPairs_getElem? N.numStates q a w]
  rfl

/-- Exact prefix decoder recovering `(N, rest)` from `encodeNormTM1 N ++ rest`. -/
def decodeNormTM1 (xs : List Bool) : Option (NormTM1 × List Bool) :=
  match decodeUnaryPref xs with
  | none => none
  | some (n, r₁) =>
    match decodeListEntries n ((n + 3) * 9) r₁ with
    | none => none
    | some (entries, rest) =>
      if entries.length = (n + 3) * 9 then
        some (⟨n, buildDeltaFromEntries n entries⟩, rest)
      else none

/-- Prefix round-trip decoding theorem for `encodeNormTM1`. -/
theorem decodeNormTM1_encodeNormTM1 (N : NormTM1) (rest : List Bool) :
    decodeNormTM1 (encodeNormTM1 N ++ rest) = some (N, rest) := by
  simp only [encodeNormTM1_priv, List.append_assoc, decodeNormTM1, decodeUnaryPref_encode]
  have hdec := decodeListEntries_encode N.numStates (normTM1Entries N) rest
  rw [length_normTM1Entries] at hdec
  rw [hdec]
  have hlen : (normTM1Entries N).length = (N.numStates + 3) * 9 := length_normTM1Entries N
  simp only [hlen, ↓reduceIte, Option.some.injEq]
  refine Prod.ext ?_ rfl
  cases N with
  | mk numStates δ =>
    have hb : buildDeltaFromEntries numStates (normTM1Entries ⟨numStates, δ⟩) = δ :=
      buildDeltaFromEntries_normTM1 ⟨numStates, δ⟩
    rw [hb]

/-- Prefix-freeness and global injectivity of `encodeNormTM1`: if `encodeNormTM1 N₁ ++ r₁`
equals `encodeNormTM1 N₂ ++ r₂`, then `N₁ = N₂` and `r₁ = r₂`. -/
theorem encodeNormTM1_prefixFree {N₁ N₂ : NormTM1} {r₁ r₂ : List Bool}
    (h : encodeNormTM1 N₁ ++ r₁ = encodeNormTM1 N₂ ++ r₂) : N₁ = N₂ ∧ r₁ = r₂ := by
  have h1 := congrArg decodeNormTM1 h
  rw [decodeNormTM1_encodeNormTM1, decodeNormTM1_encodeNormTM1] at h1
  exact Prod.mk.inj (Option.some.inj h1)

/-- Injectivity of canonical binary machine coding `encodeNormTM1`. -/
theorem encodeNormTM1_injective : Function.Injective encodeNormTM1 := fun N₁ N₂ h ↦
  (encodeNormTM1_prefixFree (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Typed configuration single step of `N : NormTM1` on `input`. -/
@[expose] def normTM1StepCfg (N : NormTM1) (input : List Bool)
    (c : MultiTapeTM.Cfg N.toTM input) : MultiTapeTM.Cfg N.toTM input :=
  let q : Fin (N.numStates + 3) := c.q
  if q = (1 : Fin (N.numStates + 3)) ∨ q = (2 : Fin (N.numStates + 3)) then c
  else
    let r := N.δ q (input[c.inPos]?) (c.work 0 (c.workPos 0))
    ⟨r.1, r.2.2.1.moveNat c.inPos input.length, HeadMove.moveNat_le c.inPos_le _,
      fun _ ↦ Function.update (c.work 0) (c.workPos 0) r.2.1,
      fun _ ↦ c.workPos 0 + r.2.2.2.toInt⟩

/-- Explicit `t`-step iterated configuration of `N : NormTM1` on `input`. -/
@[expose] def normTM1RunCfg (N : NormTM1) (input : List Bool) (t : ℕ) :
    MultiTapeTM.Cfg N.toTM input :=
  (normTM1StepCfg N input)^[t] (N.toTM.initCfg input)

private lemma normTM1RunCfg_succ (N : NormTM1) (input : List Bool) (t : ℕ) :
    normTM1RunCfg N input (t + 1) = normTM1StepCfg N input (normTM1RunCfg N input t) :=
  Function.iterate_succ_apply' _ _ _

private lemma normTM1RunCfg_add (N : NormTM1) (input : List Bool) (a b : ℕ) :
    normTM1RunCfg N input (a + b) = (normTM1StepCfg N input)^[a] (normTM1RunCfg N input b) :=
  Function.iterate_add_apply _ _ _ _

private lemma normTM1_one_val (n : ℕ) : (1 : Fin (n + 3)).val = 1 :=
  Nat.mod_eq_of_lt (show 1 < n + 3 by omega)

private lemma normTM1_two_val (n : ℕ) : (2 : Fin (n + 3)).val = 2 :=
  Nat.mod_eq_of_lt (show 2 < n + 3 by omega)

private lemma normTM1_one_ne_two (n : ℕ) : (1 : Fin (n + 3)) ≠ 2 := by
  intro h; have hv := congrArg Fin.val h; rw [normTM1_one_val, normTM1_two_val] at hv; omega

private lemma normTM1StepCfg_halt {N : NormTM1} {input : List Bool}
    {c : MultiTapeTM.Cfg N.toTM input}
    (h : (c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
      (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))) :
    normTM1StepCfg N input c = c := by
  dsimp only [normTM1StepCfg]
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma normTM1StepCfg_nonhalt {N : NormTM1} {input : List Bool}
    {c : MultiTapeTM.Cfg N.toTM input}
    (hhalt : ¬ ((c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
        (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3)))) :
    normTM1StepCfg N input c =
      let r := N.δ c.q (input[c.inPos]?) (c.work 0 (c.workPos 0))
      ⟨r.1, r.2.2.1.moveNat c.inPos input.length, HeadMove.moveNat_le c.inPos_le _,
        fun _ ↦ Function.update (c.work 0) (c.workPos 0) r.2.1,
        fun _ ↦ c.workPos 0 + r.2.2.2.toInt⟩ := by
  dsimp only [normTM1StepCfg]
  split_ifs with h'
  · exact absurd h' hhalt
  · rfl

private lemma normTM1_iter_halt {N : NormTM1} {input : List Bool}
    (k : ℕ) (c : MultiTapeTM.Cfg N.toTM input)
    (hc : (c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
      (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))) :
    (normTM1StepCfg N input)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, normTM1StepCfg_halt hc]

private lemma normTM1RunCfg_step_nonhalt {N : NormTM1} {input : List Bool}
    (c₁ c₂ : MultiTapeTM.Cfg N.toTM input) :
    N.toTM.Step input c₁ c₂ ↔
      (c₁.q : Fin (N.numStates + 3)) ≠ (1 : Fin (N.numStates + 3)) ∧
      (c₁.q : Fin (N.numStates + 3)) ≠ (2 : Fin (N.numStates + 3)) ∧
      normTM1StepCfg N input c₁ = c₂ := by
  constructor
  · rintro ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hwork⟩
    have hq1 : (c₁.q : Fin (N.numStates + 3)) ≠ (1 : Fin (N.numStates + 3)) := hna
    have hq2 : (c₁.q : Fin (N.numStates + 3)) ≠ (2 : Fin (N.numStates + 3)) := hnr
    refine ⟨hq1, hq2, ?_⟩
    have htr' : N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0)) =
        (c₂.q, w' 0, dIn, dW 0) := by
      have htr0 : (N.toTM).trans c₁.q (input[c₁.inPos]?) (fun i ↦ c₁.work i (c₁.workPos i))
          c₂.q w' dIn dW := htr
      change ((N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).1,
          fun _ : Fin 1 ↦ (N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).2.1,
          (N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).2.2.1,
          fun _ : Fin 1 ↦ (N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).2.2.2) =
          (c₂.q, w', dIn, dW) at htr0
      have h1 := congrArg Prod.fst htr0
      have h2 := congrFun (congrArg (fun p ↦ p.2.1) htr0) 0
      have h3 := congrArg (fun p ↦ p.2.2.1) htr0
      have h4 := congrFun (congrArg (fun p ↦ p.2.2.2) htr0) 0
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    rw [normTM1StepCfg_nonhalt (not_or.mpr ⟨hq1, hq2⟩)]
    apply MultiTapeTM.Cfg.ext
    · exact congrArg Prod.fst htr'
    · rw [hin, htr']
    · funext i j; obtain rfl := Fin.eq_zero i; rw [hwork 0, htr']
    · funext i; obtain rfl := Fin.eq_zero i; rw [hpos 0, htr']
  · rintro ⟨hq1, hq2, rfl⟩
    have hnh : ¬ ((c₁.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
        (c₁.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))) :=
      not_or.mpr ⟨hq1, hq2⟩
    refine ⟨hq1, hq2,
      fun _ ↦ (N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).2.1,
      (N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).2.2.1,
      fun _ ↦ (N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))).2.2.2,
      ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [normTM1StepCfg_nonhalt hnh]; rfl
    · rw [normTM1StepCfg_nonhalt hnh]
    · obtain rfl := Fin.eq_zero ‹_›; rw [normTM1StepCfg_nonhalt hnh]
    · obtain rfl := Fin.eq_zero ‹_›; rw [normTM1StepCfg_nonhalt hnh]

private lemma normTM1RunCfg_haltTarget_iff (N : NormTM1) (input : List Bool) (T : ℕ)
    (qTarget : Fin (N.numStates + 3)) (hqHalt : qTarget = 1 ∨ qTarget = 2) :
    (∃ c, Relation.ReachesWithin (N.toTM.Step input) T (N.toTM.initCfg input) c ∧
        (c.q : Fin (N.numStates + 3)) = qTarget) ↔
      ((normTM1RunCfg N input T).q : Fin (N.numStates + 3)) = qTarget := by
  constructor
  · rintro ⟨c, hr, hc⟩
    rcases Relation.reachesWithin_iff.mp hr with ⟨m, hm, hex⟩
    have heq : normTM1RunCfg N input m = c := by
      clear hc hm hr
      induction m generalizing c with
      | zero => exact (Relation.reachesExact_zero _ _ _).mp hex
      | succ m ih =>
        rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨z, hz, hs⟩
        rw [normTM1RunCfg_succ, ih z hz, ((normTM1RunCfg_step_nonhalt z c).mp hs).2.2]
    have hsplit : normTM1RunCfg N input T = (normTM1StepCfg N input)^[T - m] c := by
      conv_lhs => rw [← show (T - m) + m = T by omega, normTM1RunCfg_add, heq]
    rw [hsplit, normTM1_iter_halt (T - m) c (hc ▸ hqHalt), hc]
  · intro hqt
    have hreach_le : ∀ (m : ℕ), ((normTM1RunCfg N input m).q : Fin (N.numStates + 3)) = qTarget →
        ∃ k ≤ m, Relation.ReachesExact (N.toTM.Step input) k (N.toTM.initCfg input)
          (normTM1RunCfg N input k) ∧
          ((normTM1RunCfg N input k).q : Fin (N.numStates + 3)) = qTarget := by
      intro m hm
      induction m with
      | zero => exact ⟨0, le_rfl, (Relation.reachesExact_zero _ _ _).mpr rfl, hm⟩
      | succ m ih =>
        by_cases hprev : ((normTM1RunCfg N input m).q : Fin (N.numStates + 3)) = qTarget
        · rcases ih hprev with ⟨k, hk, hre, hkq⟩; exact ⟨k, by omega, hre, hkq⟩
        · have hne12 : (normTM1RunCfg N input m).q ≠ (1 : Fin (N.numStates + 3)) ∧
              (normTM1RunCfg N input m).q ≠ (2 : Fin (N.numStates + 3)) := by
            constructor <;> intro hbad
            · have hs : normTM1RunCfg N input (m + 1) = normTM1RunCfg N input m := by
                rw [normTM1RunCfg_succ, normTM1StepCfg_halt (Or.inl hbad)]
              rw [hs, hbad] at hm
              rcases hqHalt with rfl | rfl
              · exact hprev hbad
              · exact normTM1_one_ne_two N.numStates hm
            · have hs : normTM1RunCfg N input (m + 1) = normTM1RunCfg N input m := by
                rw [normTM1RunCfg_succ, normTM1StepCfg_halt (Or.inr hbad)]
              rw [hs, hbad] at hm
              rcases hqHalt with rfl | rfl
              · exact normTM1_one_ne_two N.numStates hm.symm
              · exact hprev hbad
          have hre_prev : Relation.ReachesExact (N.toTM.Step input) m (N.toTM.initCfg input)
              (normTM1RunCfg N input m) := by
            have hnot_halt : ∀ t < m, (normTM1RunCfg N input t).q ≠ (1 : Fin (N.numStates + 3)) ∧
                (normTM1RunCfg N input t).q ≠ (2 : Fin (N.numStates + 3)) := by
              intro t ht; by_contra hcon; push Not at hcon
              have hor : (normTM1RunCfg N input t).q = (1 : Fin (N.numStates + 3)) ∨
                  (normTM1RunCfg N input t).q = (2 : Fin (N.numStates + 3)) :=
                by_cases (fun h1 : (normTM1RunCfg N input t).q = (1 : Fin (N.numStates + 3)) ↦
                  Or.inl h1) (fun h1 ↦ Or.inr (hcon h1))
              have hfix : normTM1RunCfg N input m = normTM1RunCfg N input t := by
                rw [← show (m - t) + t = m by omega, normTM1RunCfg_add,
                  normTM1_iter_halt (m - t) _ hor]
              rcases hor with h1 | h2
              · exact hne12.1 (hfix ▸ h1)
              · exact hne12.2 (hfix ▸ h2)
            clear hprev hne12 hm ih
            induction m with
            | zero => exact (Relation.reachesExact_zero _ _ _).mpr rfl
            | succ m' ihm' =>
              have hn := hnot_halt m' (Nat.lt_succ_self m')
              exact (Relation.reachesExact_succ_right _ _ _ _).mpr
                ⟨normTM1RunCfg N input m', ihm' (fun t ht ↦ hnot_halt t (by omega)),
                  (normTM1RunCfg_step_nonhalt _ _).mpr
                    ⟨hn.1, hn.2, (normTM1RunCfg_succ N input m').symm⟩⟩
          exact ⟨m + 1, le_rfl, (Relation.reachesExact_succ_right _ _ _ _).mpr
            ⟨normTM1RunCfg N input m, hre_prev, (normTM1RunCfg_step_nonhalt _ _).mpr
              ⟨hne12.1, hne12.2, (normTM1RunCfg_succ N input m).symm⟩⟩, hm⟩
    rcases hreach_le T hqt with ⟨k, hk, hre, hkq⟩
    exact ⟨normTM1RunCfg N input k, Relation.reachesWithin_iff.mpr ⟨k, hk, hre⟩, hkq⟩

/-- Exact equivalence between iterated `normTM1RunCfg` and bounded acceptance of `N.toTM`. -/
theorem normTM1RunCfg_accepts_iff (N : NormTM1) (input : List Bool) (T : ℕ) :
    N.toTM.AcceptsInTime T input ↔
      ((normTM1RunCfg N input T).q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) :=
  normTM1RunCfg_haltTarget_iff N input T 1 (Or.inl rfl)

/-- Exact equivalence between iterated `normTM1RunCfg` and bounded rejection of `N.toTM`. -/
theorem normTM1RunCfg_rejects_iff (N : NormTM1) (input : List Bool) (T : ℕ) :
    N.toTM.RejectsInTime T input ↔
      ((normTM1RunCfg N input T).q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3)) :=
  normTM1RunCfg_haltTarget_iff N input T 2 (Or.inr rfl)

/-- Clocked universal evaluator for `NormTM1` machines running `T` steps on `input`. -/
@[expose] def normTM1UnivEvalInTime (N : NormTM1) (T : ℕ) (input : List Bool) : Bool :=
  let q : Fin (N.numStates + 3) := (normTM1RunCfg N input T).q
  decide (q = (1 : Fin (N.numStates + 3)))

/-- Definitional unfolding of `normTM1UnivEvalInTime`. -/
lemma normTM1UnivEvalInTime_def (N : NormTM1) (T : ℕ) (input : List Bool) :
    normTM1UnivEvalInTime N T input =
      let q : Fin (N.numStates + 3) := (normTM1RunCfg N input T).q
      decide (q = (1 : Fin (N.numStates + 3))) := rfl

/-- Universal time-bounded evaluator characterizes `N.toTM.AcceptsInTime T input`. -/
@[simp, grind =] theorem normTM1UnivEvalInTime_eq_true_iff (N : NormTM1) (T : ℕ)
    (input : List Bool) :
    normTM1UnivEvalInTime N T input = true ↔ N.toTM.AcceptsInTime T input := by
  simp only [normTM1UnivEvalInTime, decide_eq_true_eq]
  exact (normTM1RunCfg_accepts_iff N input T).symm

/-- Space-bounded single step returning `none` if work-head movement exceeds `[-S, S]`. -/
@[expose] def normTM1StepSpaceCfg (N : NormTM1) (S : ℕ) (input : List Bool)
    (st : Option (MultiTapeTM.Cfg N.toTM input)) : Option (MultiTapeTM.Cfg N.toTM input) :=
  match st with
  | none => none
  | some c =>
    let c' := normTM1StepCfg N input c
    if |c'.workPos 0| ≤ (S : ℤ) then some c' else none

private lemma normTM1RunCfg_usesSpace_of_head_le (N : NormTM1) (S : ℕ) (input : List Bool) :
    ∀ t : ℕ, (∀ k ≤ t, |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ)) →
      N.toTM.UsesSpaceAtMost S (normTM1RunCfg N input t) := by
  intro t hhd i; obtain rfl := Fin.eq_zero i
  refine ⟨hhd t le_rfl, fun j hj ↦ ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (fun k hk ↦ hhd k (by omega))
    have hpos_t := hhd t (by omega)
    rw [normTM1RunCfg_succ]
    by_cases hhalt : ((normTM1RunCfg N input t).q : Fin (N.numStates + 3)) =
          (1 : Fin (N.numStates + 3)) ∨
        ((normTM1RunCfg N input t).q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))
    · rw [normTM1StepCfg_halt hhalt]; exact hprev
    · rw [normTM1StepCfg_nonhalt hhalt]; dsimp only
      rw [Function.update_of_ne (by
        intro heq; rw [heq] at hj; exact absurd hpos_t (not_le_of_gt hj))]
      exact hprev

/-- Closed-form finite halting horizon `|(N.numStates + 3)| * (input.length + 1) * (2 * S + 1) *
3 ^ (2 * S + 1)` matching `Fintype.card (N.toTM.SpaceCfg input S)`. -/
@[expose] def normTM1SpaceHorizon (n inputLen S : ℕ) : ℕ :=
  (n + 3) * (inputLen + 1) * ((2 * S + 1) * 3 ^ (2 * S + 1))

private lemma normTM1SpaceHorizon_eq_card (N : NormTM1) (input : List Bool) (S : ℕ) :
    normTM1SpaceHorizon N.numStates input.length S =
      Fintype.card (N.toTM.SpaceCfg input S) := by
  rw [normTM1SpaceHorizon, N.toTM.card_spaceCfg input S]
  have hq : Fintype.card N.toTM.Q = N.numStates + 3 := by
    change Fintype.card (Fin (N.numStates + 3)) = N.numStates + 3; exact Fintype.card_fin _
  rw [hq]; simp [Fintype.card_bool]

/-- Space-bounded universal evaluator for `NormTM1`: simulates `N` within work tape window
`[-S, S]` for the canonical halting horizon `normTM1SpaceHorizon N.numStates input.length S`. -/
@[expose] def normTM1UnivEvalInSpace (N : NormTM1) (S : ℕ)
    (input : List Bool) : Bool :=
  let H := normTM1SpaceHorizon N.numStates input.length S
  match (normTM1StepSpaceCfg N S input)^[H] (some (N.toTM.initCfg input)) with
  | some c =>
    let q : Fin (N.numStates + 3) := c.q
    decide (q = (1 : Fin (N.numStates + 3)))
  | none => false

private lemma stepSpaceCfg_eq_some_iff (N : NormTM1) (S : ℕ) (input : List Bool) :
    ∀ t : ℕ,
      (normTM1StepSpaceCfg N S input)^[t] (some (N.toTM.initCfg input)) =
        some (normTM1RunCfg N input t) ↔
      (∀ k ≤ t, |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ)) := by
  intro t; induction t with
  | zero => simp [normTM1RunCfg]
  | succ t ih =>
    have hnone_of : ¬ (∀ k ≤ t, |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ)) →
        (normTM1StepSpaceCfg N S input)^[t] (some (N.toTM.initCfg input)) = none := by
      clear ih; intro hnot; induction t with
      | zero => simp [normTM1RunCfg] at hnot
      | succ t' iht' =>
        rw [Function.iterate_succ_apply']
        by_cases hprev : ∀ k ≤ t', |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ)
        · have hne : ¬ |(normTM1RunCfg N input (t' + 1)).workPos 0| ≤ (S : ℤ) := fun hle ↦
            hnot fun k hk ↦ (Nat.of_le_succ hk).elim (hprev k) (fun hk' ↦ hk' ▸ hle)
          have himg : (normTM1StepSpaceCfg N S input)^[t'] (some (N.toTM.initCfg input)) =
              some (normTM1RunCfg N input t') := by
            clear iht' hne hnot; induction t' with
            | zero => simp [normTM1RunCfg]
            | succ a iha =>
              rw [Function.iterate_succ_apply', iha (fun k hk ↦ hprev k (Nat.le_succ_of_le hk))]
              have hap : |(normTM1RunCfg N input (a + 1)).workPos 0| ≤ (S : ℤ) :=
                hprev (a + 1) le_rfl
              rw [normTM1RunCfg_succ] at hap ⊢; dsimp only [normTM1StepSpaceCfg]
              exact ite_eq_left_iff.mpr (fun h ↦ absurd hap h)
          rw [himg]; rw [normTM1RunCfg_succ] at hne
          dsimp only [normTM1StepSpaceCfg]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
        · rw [iht' hprev]; rfl
    rw [Function.iterate_succ_apply']
    by_cases hok : ∀ k ≤ t, |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ)
    · rw [ih.mpr hok]; dsimp only [normTM1StepSpaceCfg]; rw [← normTM1RunCfg_succ]
      split_ifs with hle
      · exact ⟨fun _ k hk ↦ (Nat.of_le_succ hk).elim (hok k) (fun hk' ↦ hk' ▸ hle), fun _ ↦ rfl⟩
      · simp only [false_iff, not_forall, not_le]
        exact ⟨t + 1, le_rfl, not_le.mp hle⟩
    · rw [hnone_of hok]; simp only [normTM1StepSpaceCfg, reduceCtorEq, false_iff]
      exact fun h ↦ hok (fun k hk ↦ h k (Nat.le_succ_of_le hk))

private lemma stepSpaceCfg_eq_none_of_not (N : NormTM1) (S : ℕ) (input : List Bool) (t : ℕ)
    (hnot : ¬ (∀ k ≤ t, |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ))) :
    (normTM1StepSpaceCfg N S input)^[t] (some (N.toTM.initCfg input)) = none := by
  cases h : (normTM1StepSpaceCfg N S input)^[t] (some (N.toTM.initCfg input)) with
  | none => rfl
  | some c =>
    exfalso; apply hnot
    clear hnot; induction t generalizing c with
    | zero => intro k hk; obtain rfl := Nat.le_zero.mp hk; simp [normTM1RunCfg]
    | succ t ih =>
      rw [Function.iterate_succ_apply'] at h
      cases hp : (normTM1StepSpaceCfg N S input)^[t] (some (N.toTM.initCfg input)) with
      | none => rw [hp] at h; cases h
      | some cp =>
        have hprev := ih cp hp
        have hcp := (stepSpaceCfg_eq_some_iff N S input t).mpr hprev
        rw [hp] at hcp; obtain rfl := Option.some.inj hcp
        rw [hp] at h; dsimp only [normTM1StepSpaceCfg] at h; split_ifs at h with hle
        intro k hk; rcases Nat.of_le_succ hk with hk' | rfl
        · exact hprev k hk'
        · rw [normTM1RunCfg_succ]; exact hle

/-- Soundness and completeness of `normTM1UnivEvalInSpace` for space-`S` acceptance. -/
theorem normTM1UnivEvalInSpace_eq_true_iff (N : NormTM1) (S : ℕ) (input : List Bool) :
    normTM1UnivEvalInSpace N S input = true ↔ N.toTM.AcceptsInSpace S input := by
  let H := normTM1SpaceHorizon N.numStates input.length S
  have hH_card : H = Fintype.card (N.toTM.SpaceCfg input S) :=
    normTM1SpaceHorizon_eq_card N input S
  have hrun_space : ∀ (k : ℕ) (c : MultiTapeTM.Cfg N.toTM input),
      Relation.ReachesExact (N.toTM.StepWithinSpace input S) k (N.toTM.initCfg input) c →
      normTM1RunCfg N input k = c ∧
        (∀ t ≤ k, |(normTM1RunCfg N input t).workPos 0| ≤ (S : ℤ)) := by
    intro k c hre; induction k generalizing c with
    | zero =>
      rcases (Relation.reachesExact_zero _ _ _).mp hre with rfl
      exact ⟨rfl, fun t ht ↦ by obtain rfl := Nat.le_zero.mp ht; simp [normTM1RunCfg]⟩
    | succ k ih =>
      rcases (Relation.reachesExact_succ_right _ _ _ _).mp hre with ⟨z, hz, ⟨_, hcs, hs⟩⟩
      rcases ih z hz with ⟨hz_eq, hz_sp⟩
      have hnext : normTM1RunCfg N input (k + 1) = c := by
        rw [normTM1RunCfg_succ, hz_eq, ((normTM1RunCfg_step_nonhalt z c).mp hs).2.2]
      exact ⟨hnext, fun t ht ↦ (Nat.of_le_succ ht).elim (hz_sp t) (fun heq ↦ by
        rw [heq, hnext]; exact (hcs 0).1)⟩
  constructor
  · intro heval; dsimp only [normTM1UnivEvalInSpace] at heval
    cases hst : (normTM1StepSpaceCfg N S input)^[H] (some (N.toTM.initCfg input)) with
    | none => rw [show normTM1SpaceHorizon N.numStates input.length S =
      H from rfl, hst] at heval; cases heval
    | some c =>
      rw [show normTM1SpaceHorizon N.numStates input.length S = H from rfl, hst] at heval
      simp only [decide_eq_true_eq] at heval
      have hok : ∀ k ≤ H, |(normTM1RunCfg N input k).workPos 0| ≤ (S : ℤ) := by
        by_contra hnot; rw [stepSpaceCfg_eq_none_of_not N S input H hnot] at hst; cases hst
      have hceq : normTM1RunCfg N input H = c := by
        rw [(stepSpaceCfg_eq_some_iff N S input H).mpr hok] at hst; exact Option.some.inj hst
      have hreach_space : ∀ m ≤ H,
          (∀ t < m, (normTM1RunCfg N input t).q ≠ (1 : Fin (N.numStates + 3)) ∧
            (normTM1RunCfg N input t).q ≠ (2 : Fin (N.numStates + 3))) →
          Relation.ReachesExact (N.toTM.StepWithinSpace input S) m (N.toTM.initCfg input)
            (normTM1RunCfg N input m) := by
        intro m hm hnh; induction m with
        | zero => exact (Relation.reachesExact_zero _ _ _).mpr rfl
        | succ m ihm =>
          have hn := hnh m (Nat.lt_succ_self m)
          exact (Relation.reachesExact_succ_right _ _ _ _).mpr
            ⟨normTM1RunCfg N input m, ihm (Nat.le_of_succ_le hm) (fun t ht ↦ hnh t (by omega)),
              ⟨normTM1RunCfg_usesSpace_of_head_le N S input m
                (fun k hk ↦ hok k (le_trans hk (Nat.le_of_succ_le hm))),
               normTM1RunCfg_usesSpace_of_head_le N S input (m + 1)
                (fun k hk ↦ hok k (le_trans hk hm)),
               (normTM1RunCfg_step_nonhalt _ _).mpr
                ⟨hn.1, hn.2, (normTM1RunCfg_succ N input m).symm⟩⟩⟩
      classical
      have hex : ∃ t : ℕ, t ≤ H ∧
          ((normTM1RunCfg N input t).q = (1 : Fin (N.numStates + 3)) ∨
           (normTM1RunCfg N input t).q = (2 : Fin (N.numStates + 3))) :=
        ⟨H, le_rfl, Or.inl (hceq ▸ heval)⟩
      let m := Nat.find hex
      have hm : m ≤ H ∧ ((normTM1RunCfg N input m).q = (1 : Fin (N.numStates + 3)) ∨
          (normTM1RunCfg N input m).q = (2 : Fin (N.numStates + 3))) := Nat.find_spec hex
      have hmq1 : (normTM1RunCfg N input m).q = (1 : Fin (N.numStates + 3)) := by
        rcases hm.2 with h1 | h2
        · exact h1
        · exfalso
          have hfix : normTM1RunCfg N input H = normTM1RunCfg N input m := by
            rw [← show (H - m) + m = H by omega, normTM1RunCfg_add,
              normTM1_iter_halt (H - m) _ (Or.inr h2)]
          have hqeq : (normTM1RunCfg N input H).q = (normTM1RunCfg N input m).q :=
            congrArg MultiTapeTM.Cfg.q hfix
          rw [hceq, heval, h2] at hqeq; exact normTM1_one_ne_two N.numStates hqeq
      have hnh : ∀ t < m, (normTM1RunCfg N input t).q ≠ (1 : Fin (N.numStates + 3)) ∧
          (normTM1RunCfg N input t).q ≠ (2 : Fin (N.numStates + 3)) := fun t ht ↦ by
        have hnot := Nat.find_min hex ht; push Not at hnot
        exact hnot (Nat.le_of_lt (Nat.lt_of_lt_of_le ht hm.1))
      exact ⟨normTM1RunCfg N input m, Relation.ReachesExact.reflTransGen (hreach_space m hm.1 hnh),
        by change (normTM1RunCfg N input m).q ∈ ({(1 : Fin (N.numStates + 3))} : Set _); exact hmq1⟩
  · rintro ⟨c, hr, ha⟩
    have hc1 : (c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) := ha
    rcases Relation.reachesWithin_iff.mp
        (N.toTM.deterministic_halting_time_le_card_spaceCfg input S hr) with ⟨m, hm, hre⟩
    have hmH : m ≤ H := hH_card ▸ le_trans hm (Nat.sub_le _ _)
    rcases hrun_space m c hre with ⟨hm_eq, hm_sp⟩
    have hH_sp : ∀ t ≤ H, |(normTM1RunCfg N input t).workPos 0| ≤ (S : ℤ) := fun t ht ↦ by
      by_cases htm : t ≤ m
      · exact hm_sp t htm
      · have hfix : normTM1RunCfg N input t = c := by
          rw [← show (t - m) + m = t by omega, normTM1RunCfg_add, hm_eq,
            normTM1_iter_halt (t - m) c (Or.inl hc1)]
        rw [hfix, ← hm_eq]; exact hm_sp m le_rfl
    have hfixH : normTM1RunCfg N input H = c := by
      rw [← show (H - m) + m = H by omega, normTM1RunCfg_add, hm_eq,
        normTM1_iter_halt (H - m) c (Or.inl hc1)]
    dsimp only [normTM1UnivEvalInSpace]
    rw [show normTM1SpaceHorizon N.numStates input.length S = H from rfl,
      (stepSpaceCfg_eq_some_iff N S input H).mpr hH_sp, hfixH]
    simp [hc1]

/-! ### Section 2: Computable Finite-Window Table Simulator -/

private def headMoveToNat : HeadMove → ℕ | .left => 0 | .stay => 1 | .right => 2

private def natToOptBool : ℕ → Option Bool | 0 => none | 1 => some false | _ => some true

private def natToHeadMove : ℕ → HeadMove | 0 => .left | 1 => .stay | _ => .right

private def rawMoveNat (p bound : ℕ) (d : ℕ) : ℕ :=
  match d with | 0 => p - 1 | 1 => p | _ => min bound (p + 1)

private lemma rawMoveNat_eq (p bound : ℕ) (d : HeadMove) :
    rawMoveNat p bound (headMoveToNat d) = d.moveNat p bound := by
  cases d <;> simp [rawMoveNat, headMoveToNat, HeadMove.moveNat_def]

private def decodeUnaryPrefAt (xs : List Bool) (pos : ℕ) : Option (ℕ × ℕ) :=
  let sub := xs.drop pos
  let k := sub.findIdx (· == false)
  if k < sub.length then some (k, pos + k + 1) else none

private lemma decodeUnaryPrefAt_eq (xs : List Bool) (pos : ℕ) :
    (decodeUnaryPrefAt xs pos).map (fun p ↦ (p.1, xs.drop p.2)) =
      decodeUnaryPref (xs.drop pos) := by
  have hgen : ∀ l : List Bool,
      ((let k := l.findIdx (· == false)
        if k < l.length then some (k, k + 1) else none).map fun p ↦ (p.1, l.drop p.2)) =
      decodeUnaryPref l := by
    intro l; induction l with
    | nil => simp [decodeUnaryPref]
    | cons b bs ih =>
      cases b with
      | false => simp [decodeUnaryPref, List.findIdx_cons]
      | true =>
        have hidx : (true :: bs).findIdx (· == false) = bs.findIdx (· == false) + 1 := by
          simp [List.findIdx_cons]
        dsimp only; rw [hidx, List.length_cons]
        by_cases hlt : bs.findIdx (· == false) < bs.length
        · have hlt2 : bs.findIdx (· == false) + 1 < bs.length + 1 := Nat.add_lt_add_right hlt 1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h), Option.map_some, List.drop_succ_cons]
          have hih := ih; simp only [hlt, ↓reduceIte, Option.map_some] at hih
          rw [decodeUnaryPref, ← hih]; rfl
        · have hlt2 : ¬ (bs.findIdx (· == false) + 1 < bs.length + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2), Option.map_none]
          simp only [hlt, ↓reduceIte, Option.map_none] at ih; rw [decodeUnaryPref, ← ih]; rfl
  rcases h : decodeUnaryPref (xs.drop pos) with _ | ⟨k, rest⟩
  · have := hgen (xs.drop pos); rw [h] at this; dsimp only [decodeUnaryPrefAt]
    split_ifs with hlt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Option.map_some] at this; cases this
    · rfl
  · have := hgen (xs.drop pos); rw [h] at this; dsimp only [decodeUnaryPrefAt]
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, add_assoc]
      exact ⟨this.1, by simpa [List.drop_drop, add_comm, add_left_comm, add_assoc] using this.2⟩
    · simp only [hlt, ↓reduceIte, Option.map_none] at this; cases this

private def decodeOptBoolAt (xs : List Bool) (pos : ℕ) : Option (ℕ × ℕ) :=
  match xs[pos]? with
  | some false => some (0, pos + 1)
  | some true =>
    match xs[pos + 1]? with
    | some false => some (1, pos + 2) | some true => some (2, pos + 2) | none => none
  | none => none

private def decodeHeadMoveAt (xs : List Bool) (pos : ℕ) : Option (ℕ × ℕ) :=
  match xs[pos]?, xs[pos + 1]? with
  | some false, some false => some (0, pos + 2)
  | some false, some true => some (1, pos + 2)
  | some true, some false => some (2, pos + 2)
  | _, _ => none

private lemma decodeOptBoolAt_eq (xs : List Bool) (pos : ℕ) :
    (decodeOptBoolAt xs pos).map (fun p ↦ (natToOptBool p.1, xs.drop p.2)) =
      decodeOptBool (xs.drop pos) := by
  have h1 : ∀ a rest, xs.drop pos = a :: rest → xs[pos]? = some a := fun a rest h ↦ by
    have := List.getElem?_drop (xs := xs) (i := pos) (j :=
      0); rw [add_zero] at this; rw [← this, h]; rfl
  cases hd : xs.drop pos with
  | nil =>
    have hnone : xs[pos]? = none := by
      rw [List.getElem?_eq_none_iff]; have := congrArg List.length hd; simp at this; omega
    simp [decodeOptBoolAt, hnone, decodeOptBool]
  | cons a t =>
    have h0 := h1 a t hd
    cases a with
    | false =>
      have hdrop : xs.drop (pos + 1) = t := by
        simpa [List.drop_succ_cons, List.drop_drop, add_comm] using congrArg List.tail hd
      simp [decodeOptBoolAt, h0, decodeOptBool, natToOptBool, hdrop]
    | true =>
      cases t with
      | nil =>
        have hnone : xs[pos + 1]? = none := by
          rw [List.getElem?_eq_none_iff]; have := congrArg List.length hd; simp at this; omega
        simp [decodeOptBoolAt, h0, hnone, decodeOptBool]
      | cons b t' =>
        have hpos1 : xs[pos + 1]? = some b := by
          have := List.getElem?_drop (xs := xs) (i := pos) (j := 1); rw [← this, hd]; rfl
        have hdrop2 : xs.drop (pos + 2) = t' := by
          simpa [List.drop_drop, add_comm] using congrArg (List.drop 2) hd
        cases b <;> simp [decodeOptBoolAt, h0, hpos1, decodeOptBool, natToOptBool, hdrop2]

private lemma decodeHeadMoveAt_eq (xs : List Bool) (pos : ℕ) :
    (decodeHeadMoveAt xs pos).map (fun p ↦ (natToHeadMove p.1, xs.drop p.2)) =
      decodeHeadMove (xs.drop pos) := by
  cases hd : xs.drop pos with
  | nil =>
    have hnone : xs[pos]? = none := by
      rw [List.getElem?_eq_none_iff]; have := congrArg List.length hd; simp at this; omega
    simp [decodeHeadMoveAt, hnone, decodeHeadMove]
  | cons a t =>
    have h0 : xs[pos]? = some a := by
      have := List.getElem?_drop (xs := xs) (i := pos) (j :=
        0); rw [add_zero] at this; rw [← this, hd]; rfl
    cases t with
    | nil =>
      have hnone : xs[pos + 1]? = none := by
        rw [List.getElem?_eq_none_iff]; have := congrArg List.length hd; simp at this; omega
      simp [decodeHeadMoveAt, h0, hnone, decodeHeadMove]
    | cons b t' =>
      have h1 : xs[pos + 1]? = some b := by
        have := List.getElem?_drop (xs := xs) (i := pos) (j := 1); rw [← this, hd]; rfl
      have hdrop2 : xs.drop (pos + 2) = t' := by
        simpa [List.drop_drop, add_comm] using congrArg (List.drop 2) hd
      cases a <;> cases b <;>
        simp [decodeHeadMoveAt, h0, h1, decodeHeadMove, natToHeadMove, hdrop2]

private def decodeRawEntryAt (n : ℕ) (xs : List Bool) (pos : ℕ) :
    Option ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  match decodeUnaryPrefAt xs pos with
  | none => none
  | some (q', p₁) =>
    if q' < n + 3 then
      match decodeOptBoolAt xs p₁ with
      | none => none
      | some (w', p₂) =>
        match decodeHeadMoveAt xs p₂ with
        | none => none
        | some (dIn, p₃) =>
          match decodeHeadMoveAt xs p₃ with
          | none => none
          | some (dW, p₄) => some ((q', w', dIn, dW), p₄)
    else none

private def rawStepRawEntry (entries : List (ℕ × ℕ × ℕ × ℕ)) (input : List Bool)
    (S : ℕ) (st : Option (ℕ × ℕ × List ℕ × ℕ)) : Option (ℕ × ℕ × List ℕ × ℕ) :=
  match st with
  | none => none
  | some (q, inPos, win, wIdx) =>
    if q = 1 ∨ q = 2 then some (q, inPos, win, wIdx)
    else
      let row := entries.getD
        (q * 9 + optBoolToNat input[inPos]? * 3 + win.getD wIdx 0) (0, 0, 1, 1)
      let inPos' := rawMoveNat inPos input.length row.2.2.1
      let win' := win.set wIdx row.2.1
      match row.2.2.2 with
      | 0 => if 0 < wIdx then some (row.1, inPos', win', wIdx - 1) else none
      | 1 => some (row.1, inPos', win', wIdx)
      | _ => if wIdx + 1 < 2 * S + 1 then some (row.1, inPos', win', wIdx + 1) else none

private lemma decodeRawEntryAt_encode (n : ℕ) (xs : List Bool) (pos : ℕ)
    (e : Fin (n + 3) × Option Bool × HeadMove × HeadMove) (tail : List Bool)
    (hdrop : xs.drop pos = encodeTransitionEntry n e ++ tail) :
    ∃ pos', decodeRawEntryAt n xs pos =
        some ((e.1.val, optBoolToNat e.2.1, headMoveToNat e.2.2.1, headMoveToNat e.2.2.2), pos') ∧
      xs.drop pos' = tail := by
  have h1 := decodeUnaryPrefAt_eq xs pos
  rw [hdrop, encodeTransitionEntry, encodeStateIdx, List.append_assoc, List.append_assoc,
    List.append_assoc, decodeUnaryPref_encode] at h1
  cases hdu : decodeUnaryPrefAt xs pos with
  | none => rw [hdu] at h1; simp at h1
  | some p1 =>
    rw [hdu] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨hq1, hd1⟩
    have h2 := decodeOptBoolAt_eq xs p1.2; rw [hd1, decodeOptBool_encode] at h2
    cases hdo : decodeOptBoolAt xs p1.2 with
    | none => rw [hdo] at h2; simp at h2
    | some p2 =>
      rw [hdo] at h2; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨hw, hd2⟩
      have hw_eq : p2.1 = optBoolToNat e.2.1 := by
        have hbound : p2.1 < 3 := by
          dsimp only [decodeOptBoolAt] at hdo
          rcases hxs1 : xs[p1.2]? with _ | (_ | _) <;> rw [hxs1] at hdo
          · cases hdo
          · cases hdo; omega
          · rcases hxs2 : xs[p1.2 +
            1]? with _ | (_ | _) <;> rw [hxs2] at hdo <;> cases hdo <;> omega
        clear * - hw hbound
        rcases he2 : e.2.1 with _ | (_ | _) <;>
          interval_cases hp : p2.1 <;> simp [optBoolToNat, natToOptBool, he2] at hw ⊢
      have h3 := decodeHeadMoveAt_eq xs p2.2; rw [hd2, decodeHeadMove_encode] at h3
      cases hd3 : decodeHeadMoveAt xs p2.2 with
      | none => rw [hd3] at h3; simp at h3
      | some p3 =>
        rw [hd3] at h3; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
        rcases h3 with ⟨hdIn, hd3'⟩
        have hdIn_eq : p3.1 = headMoveToNat e.2.2.1 := by
          have hb : p3.1 < 3 := by
            dsimp only [decodeHeadMoveAt] at hd3
            rcases hxs1 : xs[p2.2]? with _ | (_ | _) <;>
              rcases hxs2 : xs[p2.2 +
                1]? with _ | (_ | _) <;> rw [hxs1, hxs2] at hd3 <;> cases hd3 <;> omega
          clear * - hdIn hb
          cases hd : e.2.2.1 <;> interval_cases hp : p3.1 <;>
            simp [headMoveToNat, natToHeadMove, hd] at hdIn ⊢
        have h4 := decodeHeadMoveAt_eq xs p3.2; rw [hd3', decodeHeadMove_encode] at h4
        cases hd4 : decodeHeadMoveAt xs p3.2 with
        | none => rw [hd4] at h4; simp at h4
        | some p4 =>
          rw [hd4] at h4; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
          rcases h4 with ⟨hdW, hd4'⟩
          have hdW_eq : p4.1 = headMoveToNat e.2.2.2 := by
            have hb : p4.1 < 3 := by
              dsimp only [decodeHeadMoveAt] at hd4
              rcases hxs1 : xs[p3.2]? with _ | (_ | _) <;>
                rcases hxs2 : xs[p3.2 +
                  1]? with _ | (_ | _) <;> rw [hxs1, hxs2] at hd4 <;> cases hd4 <;> omega
            clear * - hdW hb
            cases hd : e.2.2.2 <;> interval_cases hp : p4.1 <;>
              simp [headMoveToNat, natToHeadMove, hd] at hdW ⊢
          exact ⟨p4.2, by
            simp [decodeRawEntryAt, hdu, hq1, e.1.isLt, hdo, hd3, hd4, hw_eq, hdIn_eq, hdW_eq],
            hd4'⟩

private def decodeRawTableAux (n : ℕ) (xs : List Bool) (m pos : ℕ) :
    Option (List (ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  match m with
  | 0 => some ([], pos)
  | m' + 1 =>
    match decodeRawEntryAt n xs pos with
    | none => none
    | some (e, pos') => (decodeRawTableAux n xs m' pos').map fun p ↦ (e :: p.1, p.2)

private lemma decodeRawTableAux_encode (n : ℕ) (xs : List Bool) (pos : ℕ)
    (es : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) (tail : List Bool)
    (hdrop : xs.drop pos = encodeListEntries n es ++ tail) :
    ∃ pos', decodeRawTableAux n xs es.length pos =
        some (es.map fun e ↦
          (e.1.val, optBoolToNat e.2.1, headMoveToNat e.2.2.1, headMoveToNat e.2.2.2), pos') ∧
      xs.drop pos' = tail := by
  induction es generalizing pos with
  | nil => exact ⟨pos, by simp [decodeRawTableAux], by simpa [encodeListEntries] using hdrop⟩
  | cons e es ih =>
    simp only [encodeListEntries, List.flatMap_cons, List.append_assoc] at hdrop
    rcases decodeRawEntryAt_encode n xs pos e (encodeListEntries n es ++ tail) hdrop with
      ⟨pos₁, hdec1, hdrop1⟩
    rcases ih pos₁ hdrop1 with ⟨pos₂, hdec2, hdrop2⟩
    exact ⟨pos₂, by simp [decodeRawTableAux, hdec1, hdec2], hdrop2⟩

/-- Raw tuple-table prefix decoder returning `(numStates, rawEntries)` for any `List Bool`. -/
def decodeRawTable (xs : List Bool) : Option (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  match decodeUnaryPrefAt xs 0 with
  | none => none
  | some (n, p₁) =>
    match decodeRawTableAux n xs ((n + 3) * 9) p₁ with
    | none => none
    | some (entries, _) => some (n, entries)

private lemma decodeRawTable_encode (N : NormTM1) (rest : List Bool) :
    decodeRawTable (encodeNormTM1 N ++ rest) =
      some (N.numStates, (normTM1Entries N).map fun r ↦
        (r.1.val, optBoolToNat r.2.1, headMoveToNat r.2.2.1, headMoveToNat r.2.2.2)) := by
  have h1 := decodeUnaryPrefAt_eq (encodeNormTM1 N ++ rest) 0
  have hL : List.drop 0 (encodeNormTM1 N ++ rest) = encodeUnaryPref N.numStates ++
      (encodeListEntries N.numStates (normTM1Entries N) ++ rest) := by
    rw [List.drop_zero, encodeNormTM1_priv, List.append_assoc]
  rw [hL, decodeUnaryPref_encode] at h1
  cases hdu : decodeUnaryPrefAt (encodeNormTM1 N ++ rest) 0 with
  | none => rw [hdu] at h1; simp at h1
  | some p1 =>
    rw [hdu] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨hn, hdrop⟩
    have haux := decodeRawTableAux_encode N.numStates (encodeNormTM1 N ++ rest) p1.2
      (normTM1Entries N) rest hdrop
    rcases haux with ⟨pos₂, hdec, _⟩; rw [length_normTM1Entries] at hdec
    rcases p1 with ⟨n1, p1'⟩; dsimp only at hn hdec; subst hn
    dsimp only [decodeRawTable]; rw [hdu]; dsimp only; rw [hdec]

private lemma rawEntriesFromNormTM1_getD (N : NormTM1) (q : Fin (N.numStates + 3))
    (a w : Option Bool) :
    ((normTM1Entries N).map fun r ↦
      (r.1.val, optBoolToNat r.2.1, headMoveToNat r.2.2.1, headMoveToNat r.2.2.2)).getD
        (q.val * 9 + optBoolToNat a * 3 + optBoolToNat w) (0, 0, 1, 1) =
    let r := N.δ q a w
    (r.1.val, optBoolToNat r.2.1, headMoveToNat r.2.2.1, headMoveToNat r.2.2.2) := by
  have hget := normTM1KeyPairs_getElem? N.numStates q a w
  simp only [normTM1Entries, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, hget]
  rfl

/-- Windowed computable time evaluator for decoded raw tables. -/
def normTM1RawEvalTimeBool (xs : List Bool) (T : ℕ) (input : List Bool) : Bool :=
  match decodeRawTable xs with
  | none => false
  | some (_, entries) =>
    let initWin := List.replicate (2 * T + 1) 0
    match (rawStepRawEntry entries input T)^[T] (some (0, 0, initWin, T)) with
    | some (q, _, _, _) => decide (q = 1)
    | none => false

/-- Windowed computable space evaluator for decoded raw tables. -/
def normTM1RawEvalSpaceBool (xs : List Bool) (S : ℕ) (input : List Bool) : Bool :=
  match decodeRawTable xs with
  | none => false
  | some (n, entries) =>
    let H := normTM1SpaceHorizon n input.length S
    let initWin := List.replicate (2 * S + 1) 0
    match (rawStepRawEntry entries input S)^[H] (some (0, 0, initWin, S)) with
    | some (q, _, _, _) => decide (q = 1)
    | none => false

private lemma rawStep_sim_normTM1StepCfg (N : NormTM1) (S : ℕ) (input : List Bool) :
    let rawEntries := (normTM1Entries N).map fun r ↦
      (r.1.val, optBoolToNat r.2.1, headMoveToNat r.2.2.1, headMoveToNat r.2.2.2)
    ∀ (c : MultiTapeTM.Cfg N.toTM input) (win : List ℕ),
      |c.workPos 0| ≤ (S : ℤ) → win.length = 2 * S + 1 →
      (∀ k : ℕ, k < 2 * S + 1 → win.getD k 0 = optBoolToNat (c.work 0 ((k : ℤ) - (S : ℤ)))) →
      let c' := normTM1StepCfg N input c
      let res := rawStepRawEntry rawEntries input S
        (some ((c.q : Fin (N.numStates + 3)).val, c.inPos, win, (c.workPos 0 + (S : ℤ)).toNat))
      if |c'.workPos 0| ≤ (S : ℤ) then
        ∃ win', res = some ((c'.q : Fin (N.numStates + 3)).val, c'.inPos, win',
          (c'.workPos 0 + (S : ℤ)).toNat) ∧ win'.length = 2 * S + 1 ∧
          (∀ k : ℕ, k < 2 * S + 1 → win'.getD k 0 = optBoolToNat (c'.work 0 ((k : ℤ) - (S : ℤ))))
      else res = none := by
  intro rawEntries c win hc_wp hwin_len hwin_eq; dsimp only
  have hwIdx_lt : (c.workPos 0 + (S : ℤ)).toNat < 2 * S + 1 := by
    have := neg_le_of_abs_le hc_wp; have := le_of_abs_le hc_wp; omega
  have hwIdx_sub : ((c.workPos 0 + (S : ℤ)).toNat : ℤ) - (S : ℤ) = c.workPos 0 := by
    have := neg_le_of_abs_le hc_wp; omega
  have hwNat : win.getD (c.workPos 0 + (S : ℤ)).toNat 0 =
    optBoolToNat (c.work 0 (c.workPos 0)) := by
    rw [hwin_eq _ hwIdx_lt, hwIdx_sub]
  by_cases hhalt : (c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
      (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))
  · have hqval : (c.q : Fin (N.numStates + 3)).val = 1 ∨
        (c.q : Fin (N.numStates + 3)).val = 2 :=
      hhalt.imp (fun h1 ↦ (congrArg Fin.val h1).trans (normTM1_one_val N.numStates))
        (fun h2 ↦ (congrArg Fin.val h2).trans (normTM1_two_val N.numStates))
    rw [normTM1StepCfg_halt hhalt, ite_eq_left_iff.mpr (fun h ↦ absurd hc_wp h)]
    refine ⟨win, ?_, hwin_len, hwin_eq⟩
    dsimp only [rawStepRawEntry]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqval h)]
  · have hqval : ¬ ((c.q : Fin (N.numStates + 3)).val = 1 ∨
        (c.q : Fin (N.numStates + 3)).val = 2) := by
      rintro (h1 | h2) <;> apply hhalt
      · left; exact Fin.ext (h1.trans (normTM1_one_val N.numStates).symm)
      · right; exact Fin.ext (h2.trans (normTM1_two_val N.numStates).symm)
    have hrow := rawEntriesFromNormTM1_getD N c.q (input[c.inPos]?) (c.work 0 (c.workPos 0))
    have hc'_eq := normTM1StepCfg_nonhalt hhalt
    set r := N.δ c.q (input[c.inPos]?) (c.work 0 (c.workPos 0))
    set wIdx := (c.workPos 0 + (S : ℤ)).toNat
    set win' := win.set wIdx (optBoolToNat r.2.1)
    set inPos' := r.2.2.1.moveNat c.inPos input.length
    have hres_eq : rawStepRawEntry rawEntries input S
        (some ((c.q : Fin (N.numStates + 3)).val, c.inPos, win, wIdx)) =
        match r.2.2.2 with
        | .left => if 0 < wIdx then some (r.1.val, inPos', win', wIdx - 1) else none
        | .stay => some (r.1.val, inPos', win', wIdx)
        | .right => if wIdx + 1 < 2 * S + 1 then some (r.1.val, inPos', win', wIdx + 1)
            else none := by
      dsimp only [rawStepRawEntry]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqval), hwNat]
      dsimp only [rawEntries]; rw [hrow, rawMoveNat_eq]
      cases hr2 : r.2.2.2 <;> simp [headMoveToNat, hr2, win', inPos']
    rw [hc'_eq]; dsimp only
    have hwin'_len : win'.length = 2 * S + 1 := by rw [List.length_set, hwin_len]
    have hwin'_eq : ∀ k : ℕ, k < 2 * S + 1 →
        win'.getD k 0 =
          optBoolToNat (Function.update (c.work 0) (c.workPos 0) r.2.1 ((k : ℤ) - (S : ℤ))) := by
      intro k hk; by_cases hkeq : k = wIdx
      · subst hkeq; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), hwIdx_sub,
          Function.update_self]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkeq)]
        have hksub : ((k : ℤ) - (S : ℤ)) ≠ c.workPos 0 := by
          intro h; apply hkeq; have := neg_le_of_abs_le hc_wp; omega
        rw [Function.update_of_ne hksub, ← List.getD_eq_getElem?_getD, hwin_eq k hk]
    rcases r with ⟨rq, rw', rdIn, rdW⟩
    cases rdW
    · simp only [HeadMove.toInt_left]
      by_cases hpos : |c.workPos 0 + -1| ≤ (S : ℤ)
      · have hwpos : 0 < wIdx := by have := neg_le_of_abs_le hpos; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
        refine ⟨win', ?_, hwin'_len, hwin'_eq⟩
        rw [hres_eq]; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwpos h)]
        have hpos_eq : wIdx - 1 = (c.workPos 0 + -1 + (S : ℤ)).toNat := by
          have := neg_le_of_abs_le hpos; omega
        rw [hpos_eq]
      · have hnot0 : ¬ 0 < wIdx := by
          have := neg_le_of_abs_le hc_wp; have := le_of_abs_le hc_wp; rw [abs_le] at hpos; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), hres_eq]
        dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0)]
    · simp only [HeadMove.toInt_stay]
      have hpos : |c.workPos 0 + 0| ≤ (S : ℤ) := by simpa using hc_wp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
      refine ⟨win', ?_, hwin'_len, hwin'_eq⟩
      rw [hres_eq]; dsimp only [inPos']; simp [wIdx]
    · simp only [HeadMove.toInt_right]
      by_cases hpos : |c.workPos 0 + 1| ≤ (S : ℤ)
      · have hwlt : wIdx + 1 < 2 * S + 1 := by have := le_of_abs_le hpos; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
        refine ⟨win', ?_, hwin'_len, hwin'_eq⟩
        rw [hres_eq]; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwlt h)]
        have hpos_eq : wIdx + 1 = (c.workPos 0 + 1 + (S : ℤ)).toNat := by
          have := neg_le_of_abs_le hc_wp; omega
        rw [hpos_eq]
      · have hnotlt : ¬ wIdx + 1 < 2 * S + 1 := by
          have := neg_le_of_abs_le hc_wp; have := le_of_abs_le hc_wp; rw [abs_le] at hpos; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), hres_eq]
        dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt)]

private lemma rawStep_run_inv (N : NormTM1) (B : ℕ) (input : List Bool) (t : ℕ) :
    let rawEntries := (normTM1Entries N).map fun r ↦
      (r.1.val, optBoolToNat r.2.1, headMoveToNat r.2.2.1, headMoveToNat r.2.2.2)
    match (normTM1StepSpaceCfg N B input)^[t] (some (N.toTM.initCfg input)) with
    | none =>
      (rawStepRawEntry rawEntries input B)^[t] (some (0, 0, List.replicate (2 * B + 1) 0, B)) = none
    | some c =>
      |c.workPos 0| ≤ (B : ℤ) ∧
      ∃ win,
        (rawStepRawEntry rawEntries input B)^[t]
          (some (0, 0, List.replicate (2 * B + 1) 0, B)) =
        some ((c.q : Fin (N.numStates + 3)).val, c.inPos, win, (c.workPos 0 + (B : ℤ)).toNat) ∧
        win.length = 2 * B + 1 ∧
        (∀ k : ℕ, k < 2 * B + 1 → win.getD k 0 = optBoolToNat (c.work 0 ((k : ℤ) - (B : ℤ)))) := by
  intro rawEntries; induction t with
  | zero =>
    refine ⟨by simp, List.replicate (2 * B + 1) 0, ?_, by simp, fun k hk ↦ ?_⟩
    · simp only [Function.iterate_zero, id_eq, MultiTapeTM.initCfg_q, MultiTapeTM.initCfg_inPos,
        MultiTapeTM.initCfg_workPos, zero_add, Int.toNat_natCast]
      have hq0 : ((N.toTM.q₀ : Fin (N.numStates + 3)).val) = 0 := rfl
      rw [hq0]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hk, ↓reduceIte,
        Option.getD_some, MultiTapeTM.initCfg_work]
      rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    cases hprev : (normTM1StepSpaceCfg N B input)^[t] (some (N.toTM.initCfg input)) with
    | none => rw [hprev] at ih; rw [ih]; rfl
    | some c =>
      rw [hprev] at ih; rcases ih with ⟨hcwp, win, hraw, hwlen, hweq⟩; rw [hraw]
      have hstep := rawStep_sim_normTM1StepCfg N B input c win hcwp hwlen hweq
      dsimp only at hstep; dsimp only [normTM1StepSpaceCfg]
      by_cases hsp : |(normTM1StepCfg N input c).workPos 0| ≤ (B : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsp h)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsp h)] at hstep; exact ⟨hsp, hstep⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsp)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsp)] at hstep; exact hstep

/-- Exact equivalence between `normTM1RawEvalSpaceBool (encodeNormTM1 N ++ pad)` and
`normTM1UnivEvalInSpace N S input`. -/
theorem normTM1RawEvalSpaceBool_eq (N : NormTM1) (pad : List Bool) (S : ℕ) (input : List Bool) :
    normTM1RawEvalSpaceBool (encodeNormTM1 N ++ pad) S input =
      normTM1UnivEvalInSpace N S input := by
  have hinvH := rawStep_run_inv N S input (normTM1SpaceHorizon N.numStates input.length S)
  dsimp only [normTM1RawEvalSpaceBool, normTM1UnivEvalInSpace]
  rw [decodeRawTable_encode]
  cases hst : (normTM1StepSpaceCfg N S input)^[normTM1SpaceHorizon N.numStates input.length S]
      (some (N.toTM.initCfg input)) with
  | none => rw [hst] at hinvH; dsimp only; rw [hinvH]
  | some c =>
    rw [hst] at hinvH; rcases hinvH with ⟨_, win, hraw, _, _⟩
    dsimp only; rw [hraw]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun hval ↦ Fin.ext (hval.trans (normTM1_one_val N.numStates).symm),
      fun hq1 ↦ (congrArg Fin.val hq1).trans (normTM1_one_val N.numStates)⟩

/-- Exact equivalence between `normTM1RawEvalTimeBool (encodeNormTM1 N ++ pad)` and
`normTM1UnivEvalInTime N T input`. -/
theorem normTM1RawEvalTimeBool_eq (N : NormTM1) (pad : List Bool) (T : ℕ) (input : List Bool) :
    normTM1RawEvalTimeBool (encodeNormTM1 N ++ pad) T input =
      normTM1UnivEvalInTime N T input := by
  have hbound : ∀ t ≤ T, |(normTM1RunCfg N input t).workPos 0| ≤ (T : ℤ) := by
    have hself : ∀ k : ℕ, |(normTM1RunCfg N input k).workPos 0| ≤ (k : ℤ) := by
      intro k; induction k with
      | zero => simp [normTM1RunCfg]
      | succ k ih =>
        rw [normTM1RunCfg_succ]
        by_cases hhalt : ((normTM1RunCfg N input k).q : Fin (N.numStates + 3)) =
              (1 : Fin (N.numStates + 3)) ∨
            ((normTM1RunCfg N input k).q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))
        · rw [normTM1StepCfg_halt hhalt]; omega
        · rw [normTM1StepCfg_nonhalt hhalt]; dsimp only
          set q := ((normTM1RunCfg N input k).q : Fin (N.numStates + 3))
          set a := input[(normTM1RunCfg N input k).inPos]?
          set w := (normTM1RunCfg N input k).work 0 ((normTM1RunCfg N input k).workPos 0)
          have hd : |((N.δ q a w).2.2.2).toInt| ≤ 1 := by
            cases (N.δ q a w).2.2.2 <;> simp
          have := abs_add_le ((normTM1RunCfg N input k).workPos 0) ((N.δ q a w).2.2.2).toInt
          omega
    intro t ht; exact le_trans (hself t) (Int.ofNat_le.mpr ht)
  have hstep_sp := (stepSpaceCfg_eq_some_iff N T input T).mpr hbound
  have hinvT := rawStep_run_inv N T input T
  rw [hstep_sp] at hinvT; rcases hinvT with ⟨_, win, hraw, _, _⟩
  dsimp only [normTM1RawEvalTimeBool, normTM1UnivEvalInTime]
  rw [decodeRawTable_encode]
  dsimp only; rw [hraw]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  exact ⟨fun hval ↦ Fin.ext (hval.trans (normTM1_one_val N.numStates).symm),
    fun hq1 ↦ (congrArg Fin.val hq1).trans (normTM1_one_val N.numStates)⟩


/-- Non-vacuity witness: a concrete `NormTM1` machine that accepts `[true]` in `1` step and `0`
space, rejects `[false]` in `1` step and `0` space, and is faithfully simulated by both
`normTM1RawEvalTimeBool` and `normTM1RawEvalSpaceBool`. -/
private theorem witness_normTM1_universal_eval :
    let N : NormTM1 :=
      ⟨0, fun q a _ ↦
        if q = 0 then
          match a with
          | some true => (1, none, .stay, .stay)
          | _ => (2, none, .stay, .stay)
        else (q, none, .stay, .stay)⟩
    ∀ pad : List Bool,
      normTM1RawEvalTimeBool (encodeNormTM1 N ++ pad) 1 [true] = true ∧
      normTM1RawEvalTimeBool (encodeNormTM1 N ++ pad) 1 [false] = false ∧
      normTM1RawEvalSpaceBool (encodeNormTM1 N ++ pad) 0 [true] = true ∧
      normTM1RawEvalSpaceBool (encodeNormTM1 N ++ pad) 0 [false] = false := by
  intro N pad
  have h01 : (0 : Fin 3) ≠ (1 : Fin 3) := by decide
  have h02 : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
  have h21 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
  have hq0T : ((normTM1RunCfg N [true] 0).q : Fin 3) = (0 : Fin 3) := rfl
  have hq0F : ((normTM1RunCfg N [false] 0).q : Fin 3) = (0 : Fin 3) := rfl
  have hinT : (normTM1RunCfg N [true] 0).inPos = 0 := rfl
  have hinF : (normTM1RunCfg N [false] 0).inPos = 0 := rfl
  have hwT : (normTM1RunCfg N [true] 0).work 0 ((normTM1RunCfg N [true] 0).workPos 0) =
      none := rfl
  have hwF : (normTM1RunCfg N [false] 0).work 0 ((normTM1RunCfg N [false] 0).workPos 0) =
      none := rfl
  have hq1T : ((normTM1RunCfg N [true] 1).q : Fin 3) = (1 : Fin 3) := by
    rw [normTM1RunCfg_succ N [true] 0,
      normTM1StepCfg_nonhalt (by rw [hq0T]; exact not_or.mpr ⟨h01, h02⟩)]
    dsimp only
    rw [hq0T, hinT, hwT]
    simp [N]; rfl
  have hq1F : ((normTM1RunCfg N [false] 1).q : Fin 3) = (2 : Fin 3) := by
    rw [normTM1RunCfg_succ N [false] 0,
      normTM1StepCfg_nonhalt (by rw [hq0F]; exact not_or.mpr ⟨h01, h02⟩)]
    dsimp only
    rw [hq0F, hinF, hwF]
    simp [N]; rfl
  have hacc1 : N.toTM.AcceptsInTime 1 [true] :=
    (normTM1RunCfg_accepts_iff N [true] 1).mpr hq1T
  have hnot_m : ∀ m : ℕ, ¬ N.toTM.AcceptsInTime m [false] := by
    intro m hm
    have hqm := (normTM1RunCfg_accepts_iff N [false] m).mp hm
    cases m with
    | zero => exact h01 (hq0F.symm.trans hqm)
    | succ m =>
      have hfix : normTM1RunCfg N [false] (m + 1) =
          (normTM1StepCfg N [false])^[m] (normTM1RunCfg N [false] 1) :=
        normTM1RunCfg_add N [false] m 1
      have hq2 : ((normTM1RunCfg N [false] (m + 1)).q : Fin 3) = (2 : Fin 3) := by
        rw [hfix, normTM1_iter_halt m _ (Or.inr hq1F), hq1F]
      exact h21 (hq2.symm.trans hqm)
  have hsp1 : N.toTM.AcceptsInSpace 0 [true] := by
    refine ⟨⟨(1 : Fin 3), 0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩,
      Relation.ReflTransGen.single ?_,
      show ((1 : Fin 3) : N.toTM.Q) ∈ ({(1 : Fin 3)} : Set (Fin 3)) from rfl⟩
    refine ⟨N.toTM.usesSpaceAtMost_initCfg 0 [true], fun _ ↦ ⟨le_rfl, fun _ _ ↦ rfl⟩,
      h01, h02, fun _ ↦ none, .stay, fun _ ↦ .stay, ?_, by simp,
      fun _ ↦ by simp, fun _ ↦ by simp⟩
    change ((N.δ (0 : Fin 3) (some true) none).1,
        fun _ : Fin 1 ↦ (N.δ (0 : Fin 3) (some true) none).2.1,
        (N.δ (0 : Fin 3) (some true) none).2.2.1,
        fun _ : Fin 1 ↦ (N.δ (0 : Fin 3) (some true) none).2.2.2) =
      ((1 : Fin 3), (fun _ ↦ none), .stay, (fun _ ↦ .stay))
    simp [N]
  have hsp0 : ¬ N.toTM.AcceptsInSpace 0 [false] := by
    rintro ⟨c, hr, hc⟩
    have hr' : Relation.ReflTransGen (N.toTM.Step [false]) (N.toTM.initCfg [false]) c :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.2.2) _ _ hr
    rcases (Relation.reflTransGen_iff_exists_reachesExact).mp hr' with ⟨m, hex⟩
    exact hnot_m m ⟨c, Relation.reachesWithin_iff.mpr ⟨m, le_rfl, hex⟩, hc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normTM1RawEvalTimeBool_eq, normTM1UnivEvalInTime_eq_true_iff]; exact hacc1
  · rw [normTM1RawEvalTimeBool_eq]
    exact Bool.eq_false_iff.mpr fun h ↦
      hnot_m 1 ((normTM1UnivEvalInTime_eq_true_iff _ _ _).mp h)
  · rw [normTM1RawEvalSpaceBool_eq, normTM1UnivEvalInSpace_eq_true_iff]
    exact hsp1
  · rw [normTM1RawEvalSpaceBool_eq]
    exact Bool.eq_false_iff.mpr fun h ↦ hsp0 ((normTM1UnivEvalInSpace_eq_true_iff _ _ _).mp h)

end PaperLib.Computability.SchaeferHolantKernel
