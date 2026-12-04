/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.NumberInHand

/-!
# Cost-0 Reductions and Sequential Combinators for NIH and NOF Protocols

This module develops compositional protocol combinators and cost-$0$ local reductions for the
$k$-player Number-in-Hand (`CommunicationComplexity.NIHProtocol`) and Number-on-the-Forehead
(`CommunicationComplexity.NOFProtocol`) communication complexity models of
`PaperLib.Computability.CommunicationComplexity.NumberInHand`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cost-$0$ local reductions**: `NIHProtocol.pullbackNOF` turns any $c$-bit NIH protocol into a
   $c$-bit NOF protocol whenever each NOF player computes their NIH coordinate from the inputs on
   the other players' foreheads; `NIHProtocol.precompLocal` and `NOFProtocol.precompLocal` lift
   coordinatewise local preprocessing maps at zero communication cost.
2. **Sequential prefix composition and check appending**: `NIHProtocol.bindPrefix` and
   `NOFProtocol.bindPrefix` compose a $b$-bit prefix broadcast by player `i₀` with a conditional
   $c'$-bit continuation protocol in total cost `b + c'`, and `NIHProtocol.seqChecks` appends $k$
   local verification bits onto a Boolean NIH protocol in total cost `c + k`.
3. **Broadcast-and-verify equality and verification protocols**: `NIHProtocol.broadcastEq`
   implements $k$-party equality checking from an injective $b$-bit encoding in `b + k` bits,
   `NOFProtocol.broadcastAndVerify` executes a $b$-bit broadcast followed by $k$ check bits, and
   `NIHProtocol.broadcastVerifyOthers` / `NOFProtocol.broadcastVerifyOthers` verify only the
   $k - 1$ non-broadcasting players in `b + (k - 1)` bits.

## Main definitions

* `CommunicationComplexity.NIHProtocol.pullbackNOF`: cost-$0$ NOF-to-NIH pullback.
* `CommunicationComplexity.NIHProtocol.precompLocal`,
  `CommunicationComplexity.NOFProtocol.precompLocal`: cost-$0$ local preprocessing combinators.
* `CommunicationComplexity.suffixTranscript`, `CommunicationComplexity.NIHProtocol.bindPrefix`,
  `CommunicationComplexity.NOFProtocol.bindPrefix`, `CommunicationComplexity.NIHProtocol.seqChecks`:
  suffix transcript projection, prefix-broadcast sequential composition, and appended check bits.
* `CommunicationComplexity.otherPlayer`, `CommunicationComplexity.NIHProtocol.broadcastEq`,
  `CommunicationComplexity.NOFProtocol.broadcastAndVerify`,
  `CommunicationComplexity.NIHProtocol.broadcastVerifyOthers`,
  `CommunicationComplexity.NOFProtocol.broadcastVerifyOthers`: non-broadcasting player indexing
  and broadcast-and-verify protocols.

## Main results

* `CommunicationComplexity.NIHProtocol.run_pullbackNOF`,
  `CommunicationComplexity.NIHProtocol.computesOn_pullbackNOF`: evaluation and promise-correctness
  transfer for NOF-to-NIH pullbacks.
* `CommunicationComplexity.NIHProtocol.run_precompLocal`,
  `CommunicationComplexity.NIHProtocol.computesOn_precompLocal`,
  `CommunicationComplexity.NOFProtocol.run_precompLocal`,
  `CommunicationComplexity.NOFProtocol.computesOn_precompLocal`: evaluation and promise-correctness
  transfer for coordinatewise local preprocessing.
* `CommunicationComplexity.NIHProtocol.run_bindPrefix`,
  `CommunicationComplexity.NOFProtocol.run_bindPrefix`,
  `CommunicationComplexity.NIHProtocol.run_seqChecks`: evaluation laws for prefix-broadcast
  composition and appended verification checks.
* `CommunicationComplexity.NIHProtocol.computes_broadcastEq`,
  `CommunicationComplexity.NOFProtocol.run_broadcastAndVerify`,
  `CommunicationComplexity.NIHProtocol.run_broadcastVerifyOthers`,
  `CommunicationComplexity.NOFProtocol.run_broadcastVerifyOthers`: correctness of $(b + k)$-bit
  equality and evaluation formulas for broadcast-and-verify combinators.

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, Cambridge,
  1997, ISBN 0-521-56067-5.
* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, Cambridge, 2020, ISBN 978-1-108-49798-5.

## Tags

communication complexity, number-in-hand, number-on-the-forehead, protocol combinators
-/

public section

namespace CommunicationComplexity

/-! ### 1. Cost-0 Local Reductions -/

section PullbackAndPrecomp

variable {k : ℕ} {X Y : Fin k → Type*} {Z : Type*}

/-- **Cost-0 NOF-to-NIH Pullback**: if each player `i` locally computes an NIH input
`localMap i ((x_j)_{j ≠ i}) : Y i` from the coordinates visible to player `i` in the NOF model,
any $c$-bit NIH protocol `P` on `Y` pulls back to a $c$-bit NOF protocol on `X`. -/
@[expose]
def NIHProtocol.pullbackNOF {c : ℕ} (P : NIHProtocol Y Z c)
    (localMap : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → Y i) : NOFProtocol X Z c where
  speaker := P.speaker
  sendBit t i others hist := P.sendBit t i (localMap i others) hist
  out := P.out

/-- Partial transcripts of `P.pullbackNOF localMap` on `x` equal those of `P` on the locally
mapped NIH profile. -/
lemma NIHProtocol.partialTranscript_pullbackNOF {c : ℕ} (P : NIHProtocol Y Z c)
    (localMap : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → Y i) (x : ∀ j : Fin k, X j)
    (m : ℕ) (hm : m ≤ c) :
    (P.pullbackNOF localMap).partialTranscript x m hm =
      P.partialTranscript (fun i ↦ localMap i (fun j _ ↦ x j)) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    by_cases hi : i.1 < m
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ hm hi,
        NIHProtocol.partialTranscript_succ_lt _ _ _ hm hi, ih (Nat.le_of_succ_le hm)]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      subst him
      rw [NOFProtocol.partialTranscript_succ_self, NIHProtocol.partialTranscript_succ_self,
        ih (Nat.le_of_succ_le hm), NOFProtocol.stepBit_eq, NIHProtocol.stepBit_eq]
      rfl

/-- Evaluation formula for `NIHProtocol.pullbackNOF`. -/
@[grind =] lemma NIHProtocol.run_pullbackNOF {c : ℕ} (P : NIHProtocol Y Z c)
    (localMap : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → Y i) (x : ∀ j : Fin k, X j) :
    (P.pullbackNOF localMap).run x = P.run (fun i ↦ localMap i (fun j _ ↦ x j)) := by
  rw [NOFProtocol.run_eq, NIHProtocol.run_eq, NOFProtocol.transcript_eq, NIHProtocol.transcript_eq,
    P.partialTranscript_pullbackNOF localMap x c le_rfl]
  rfl

/-- Correctness transfer for `NIHProtocol.pullbackNOF`. -/
lemma NIHProtocol.computesOn_pullbackNOF {c : ℕ} {P : NIHProtocol Y Z c}
    {localMap : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → Y i}
    {DX : Set (∀ j : Fin k, X j)} {DY : Set (∀ j : Fin k, Y j)}
    {f : (∀ j : Fin k, X j) → Z} {g : (∀ j : Fin k, Y j) → Z}
    (hP : P.ComputesOn DY g)
    (hmap : ∀ x ∈ DX, (fun i ↦ localMap i (fun j _ ↦ x j)) ∈ DY ∧
      g (fun i ↦ localMap i (fun j _ ↦ x j)) = f x) :
    (P.pullbackNOF localMap).ComputesOn DX f := by
  intro x hx
  obtain ⟨hmem, heq⟩ := hmap x hx
  rw [P.run_pullbackNOF, hP _ hmem, heq]

/-- **Cost-0 NIH Local Preprocessing**: coordinatewise preprocessing `localMap : ∀ i, X i → Y i`
preserves NIH protocol cost. -/
@[expose]
def NIHProtocol.precompLocal {c : ℕ} (P : NIHProtocol Y Z c)
    (localMap : ∀ i : Fin k, X i → Y i) : NIHProtocol X Z c where
  speaker := P.speaker
  sendBit t i xi hist := P.sendBit t i (localMap i xi) hist
  out := P.out

/-- Partial transcripts of `P.precompLocal localMap` equal those of `P` on the preprocessed
profile. -/
lemma NIHProtocol.partialTranscript_precompLocal {c : ℕ} (P : NIHProtocol Y Z c)
    (localMap : ∀ i : Fin k, X i → Y i) (x : ∀ j : Fin k, X j) (m : ℕ) (hm : m ≤ c) :
    (P.precompLocal localMap).partialTranscript x m hm =
      P.partialTranscript (fun i ↦ localMap i (x i)) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    by_cases hi : i.1 < m
    · rw [NIHProtocol.partialTranscript_succ_lt _ _ _ hm hi,
        NIHProtocol.partialTranscript_succ_lt _ _ _ hm hi, ih (Nat.le_of_succ_le hm)]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      subst him
      rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.partialTranscript_succ_self,
        ih (Nat.le_of_succ_le hm), NIHProtocol.stepBit_eq, NIHProtocol.stepBit_eq]
      rfl

/-- Evaluation formula for `NIHProtocol.precompLocal`. -/
@[simp, grind =] lemma NIHProtocol.run_precompLocal {c : ℕ} (P : NIHProtocol Y Z c)
    (localMap : ∀ i : Fin k, X i → Y i) (x : ∀ j : Fin k, X j) :
    (P.precompLocal localMap).run x = P.run (fun i ↦ localMap i (x i)) := by
  rw [NIHProtocol.run_eq, NIHProtocol.run_eq, NIHProtocol.transcript_eq,
    NIHProtocol.transcript_eq, P.partialTranscript_precompLocal localMap x c le_rfl]
  rfl

/-- Correctness transfer for `NIHProtocol.precompLocal`. -/
lemma NIHProtocol.computesOn_precompLocal {c : ℕ} {P : NIHProtocol Y Z c}
    {localMap : ∀ i : Fin k, X i → Y i}
    {DX : Set (∀ j : Fin k, X j)} {DY : Set (∀ j : Fin k, Y j)}
    {f : (∀ j : Fin k, X j) → Z} {g : (∀ j : Fin k, Y j) → Z}
    (hP : P.ComputesOn DY g)
    (hmap : ∀ x ∈ DX, (fun i ↦ localMap i (x i)) ∈ DY ∧ g (fun i ↦ localMap i (x i)) = f x) :
    (P.precompLocal localMap).ComputesOn DX f := by
  intro x hx
  obtain ⟨hmem, heq⟩ := hmap x hx
  rw [P.run_precompLocal, hP _ hmem, heq]

/-- **Cost-0 NOF Coordinatewise Preprocessing**: coordinatewise preprocessing
`localMap : ∀ i, X i → Y i` preserves NOF protocol cost. -/
@[expose]
def NOFProtocol.precompLocal {c : ℕ} (P : NOFProtocol Y Z c)
    (localMap : ∀ i : Fin k, X i → Y i) : NOFProtocol X Z c where
  speaker := P.speaker
  sendBit t i others hist := P.sendBit t i (fun j hj ↦ localMap j (others j hj)) hist
  out := P.out

/-- Partial transcripts of `P.precompLocal localMap` equal those of `P` on the preprocessed
profile. -/
lemma NOFProtocol.partialTranscript_precompLocal {c : ℕ} (P : NOFProtocol Y Z c)
    (localMap : ∀ i : Fin k, X i → Y i) (x : ∀ j : Fin k, X j) (m : ℕ) (hm : m ≤ c) :
    (P.precompLocal localMap).partialTranscript x m hm =
      P.partialTranscript (fun i ↦ localMap i (x i)) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    by_cases hi : i.1 < m
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ hm hi,
        NOFProtocol.partialTranscript_succ_lt _ _ _ hm hi, ih (Nat.le_of_succ_le hm)]
    · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      subst him
      rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.partialTranscript_succ_self,
        ih (Nat.le_of_succ_le hm), NOFProtocol.stepBit_eq, NOFProtocol.stepBit_eq]
      rfl

/-- Evaluation formula for `NOFProtocol.precompLocal`. -/
@[grind =] lemma NOFProtocol.run_precompLocal {c : ℕ} (P : NOFProtocol Y Z c)
    (localMap : ∀ i : Fin k, X i → Y i) (x : ∀ j : Fin k, X j) :
    (P.precompLocal localMap).run x = P.run (fun i ↦ localMap i (x i)) := by
  rw [NOFProtocol.run_eq, NOFProtocol.run_eq, NOFProtocol.transcript_eq,
    NOFProtocol.transcript_eq, P.partialTranscript_precompLocal localMap x c le_rfl]
  rfl

/-- Correctness transfer for `NOFProtocol.precompLocal`. -/
lemma NOFProtocol.computesOn_precompLocal {c : ℕ} {P : NOFProtocol Y Z c}
    {localMap : ∀ i : Fin k, X i → Y i}
    {DX : Set (∀ j : Fin k, X j)} {DY : Set (∀ j : Fin k, Y j)}
    {f : (∀ j : Fin k, X j) → Z} {g : (∀ j : Fin k, Y j) → Z}
    (hP : P.ComputesOn DY g)
    (hmap : ∀ x ∈ DX, (fun i ↦ localMap i (x i)) ∈ DY ∧ g (fun i ↦ localMap i (x i)) = f x) :
    (P.precompLocal localMap).ComputesOn DX f := by
  intro x hx
  obtain ⟨hmem, heq⟩ := hmap x hx
  rw [P.run_precompLocal, hP _ hmem, heq]

end PullbackAndPrecomp

/-! ### 2. Sequential Prefix Composition and Check Appending -/

section SequentialCombinators

variable {k : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- Suffix projection `(Fin m → Bool) → (Fin r → Bool)` extracting entries `b, ..., b + r - 1`
when `b + r ≤ m`. -/
@[expose]
def suffixTranscript {m b r : ℕ} (_hbr : b + r ≤ m) (τ : Fin m → Bool) : Fin r → Bool :=
  fun j ↦ τ ⟨b + j.1, by omega⟩

/-- Coordinate evaluation formula for `suffixTranscript`. -/
@[simp] lemma suffixTranscript_apply {m b r : ℕ} (hbr : b + r ≤ m) (τ : Fin m → Bool)
    (j : Fin r) : suffixTranscript hbr τ j = τ ⟨b + j.1, by omega⟩ := rfl

private lemma NIHProtocol.partialTranscript_congr_idx {c : ℕ} (P : NIHProtocol X Z c)
    (x : ∀ j : Fin k, X j) {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h₁ : m₁ ≤ c) (h₂ : m₂ ≤ c)
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hi : i₁.1 = i₂.1) :
    P.partialTranscript x m₁ h₁ i₁ = P.partialTranscript x m₂ h₂ i₂ := by
  subst hm
  have heq : i₁ = i₂ := Fin.ext hi
  subst heq
  rfl

private lemma NOFProtocol.partialTranscript_congr_idx {c : ℕ} (P : NOFProtocol X Z c)
    (x : ∀ j : Fin k, X j) {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h₁ : m₁ ≤ c) (h₂ : m₂ ≤ c)
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hi : i₁.1 = i₂.1) :
    P.partialTranscript x m₁ h₁ i₁ = P.partialTranscript x m₂ h₂ i₂ := by
  subst hm
  have heq : i₁ = i₂ := Fin.ext hi
  subst heq
  rfl

/-- Prefix broadcast followed by a conditional NIH subprotocol: player `i₀` broadcasts `b` bits
`msg (x i₀)`, and all players subsequently run `Q (msg (x i₀))`. -/
@[expose]
def NIHProtocol.bindPrefix {b c' : ℕ} (i₀ : Fin k) (msg : X i₀ → Fin b → Bool)
    (Q : (Fin b → Bool) → NIHProtocol X Z c') : NIHProtocol X Z (b + c') where
  speaker t hist :=
    if ht : t.1 < b then i₀
    else (Q (prefixTranscript (Nat.le_of_not_lt ht) hist)).speaker
      ⟨t.1 - b, by omega⟩ (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le hist)
  sendBit t i xi hist :=
    if ht : t.1 < b then
      if hi : i = i₀ then msg (hi ▸ xi) ⟨t.1, ht⟩ else false
    else (Q (prefixTranscript (Nat.le_of_not_lt ht) hist)).sendBit
      ⟨t.1 - b, by omega⟩ i xi
      (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le hist)
  out τ := (Q (prefixTranscript (Nat.le_add_right b c') τ)).out (suffixTranscript le_rfl τ)

private lemma NIHProtocol.partialTranscript_bindPrefix {b c' : ℕ} (i₀ : Fin k)
    (msg : X i₀ → Fin b → Bool) (Q : (Fin b → Bool) → NIHProtocol X Z c')
    (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ) (hm : m ≤ b + c') (i : Fin m),
      (NIHProtocol.bindPrefix i₀ msg Q).partialTranscript x m hm i =
        if hi : i.1 < b then msg (x i₀) ⟨i.1, hi⟩
        else (Q (msg (x i₀))).partialTranscript x (m - b) (by omega) ⟨i.1 - b, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    -- Step 1: Coordinates `i < m` follow from the inductive hypothesis.
    by_cases him : i.1 < m
    · rw [NIHProtocol.partialTranscript_succ_lt _ _ _ hm him, ih (Nat.le_of_succ_le hm)]
      split_ifs with hi
      · rfl
      · have hsub : m + 1 - b = (m - b) + 1 := by omega
        have hidx : i.1 - b < (m - b) + 1 := by omega
        rw [NIHProtocol.partialTranscript_congr_idx (Q (msg (x i₀))) x hsub (by omega)
            (by omega) (i₁ := ⟨i.1 - b, by omega⟩) (i₂ := ⟨i.1 - b, hidx⟩) rfl,
          NIHProtocol.partialTranscript_succ_lt _ _ _ (by omega) (by dsimp only; omega)]
    -- Step 2: Coordinate `i = m` splits into prefix broadcast (`m < b`) vs continuation (`b ≤ m`).
    · have him_eq : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt him)
      subst him_eq
      rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq]
      by_cases hmb : m < b
      · have hsp : ∀ hist, (NIHProtocol.bindPrefix i₀ msg Q).speaker ⟨m, hm⟩ hist = i₀ := by
          intro hist
          change (if ht : m < b then i₀ else _) = i₀
          exact dite_eq_left_of_eq_true (eq_true hmb)
        rw [hsp]
        change (if ht : m < b then if _hi : i₀ = i₀ then msg (_hi ▸ x i₀) ⟨m, ht⟩ else false
          else _) = if hi : m < b then msg (x i₀) ⟨m, hi⟩ else _
        rw [dite_eq_left_of_eq_true (eq_true hmb), dite_eq_left_of_eq_true (eq_true rfl),
          dite_eq_left_of_eq_true (eq_true hmb)]
      · have hpref : prefixTranscript (Nat.le_of_not_lt hmb)
            ((NIHProtocol.bindPrefix i₀ msg Q).partialTranscript x m (Nat.le_of_succ_le hm)) =
            msg (x i₀) := by
          funext u
          rw [prefixTranscript_apply, ih (Nat.le_of_succ_le hm)]
          simp [u.isLt]
        have hsuf : suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt hmb)).le
            ((NIHProtocol.bindPrefix i₀ msg Q).partialTranscript x m (Nat.le_of_succ_le hm)) =
            (Q (msg (x i₀))).partialTranscript x (m - b) (by omega) := by
          funext u
          rw [suffixTranscript_apply, ih (Nat.le_of_succ_le hm)]
          have hge : ¬ (b + u.1 < b) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hge)]
          exact NIHProtocol.partialTranscript_congr_idx (Q (msg (x i₀))) x rfl _ _
            (by dsimp only; omega)
        let τm := (NIHProtocol.bindPrefix i₀ msg Q).partialTranscript x m (Nat.le_of_succ_le hm)
        have hsp : (NIHProtocol.bindPrefix i₀ msg Q).speaker ⟨m, hm⟩ τm =
            (Q (msg (x i₀))).speaker ⟨m - b, by omega⟩
              ((Q (msg (x i₀))).partialTranscript x (m - b) (by omega)) := by
          change (if ht : m < b then i₀
            else (Q (prefixTranscript (Nat.le_of_not_lt ht) τm)).speaker ⟨m - b, by omega⟩
              (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le τm)) = _
          rw [dite_eq_right_of_eq_false (eq_false hmb), hpref, hsuf]
        rw [hsp]
        let spk := (Q (msg (x i₀))).speaker ⟨m - b, by omega⟩
          ((Q (msg (x i₀))).partialTranscript x (m - b) (by omega))
        change (if ht : m < b then _
          else (Q (prefixTranscript (Nat.le_of_not_lt ht) τm)).sendBit ⟨m - b, by omega⟩
            spk (x spk) (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le τm)) =
          if hi : m < b then _ else _
        rw [dite_eq_right_of_eq_false (eq_false hmb), dite_eq_right_of_eq_false (eq_false hmb),
          hpref, hsuf]
        have hsub : m + 1 - b = (m - b) + 1 := by omega
        rw [NIHProtocol.partialTranscript_congr_idx (Q (msg (x i₀))) x hsub (by omega) (by omega)
          (i₁ := ⟨m - b, by omega⟩) (i₂ := ⟨m - b, Nat.lt_succ_self (m - b)⟩) rfl,
          NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq]

/-- Evaluation formula for `NIHProtocol.bindPrefix`: running the composite protocol matches running
`Q (msg (x i₀))`. -/
@[simp, grind =] lemma NIHProtocol.run_bindPrefix {b c' : ℕ} (i₀ : Fin k)
    (msg : X i₀ → Fin b → Bool) (Q : (Fin b → Bool) → NIHProtocol X Z c')
    (x : ∀ j : Fin k, X j) :
    (NIHProtocol.bindPrefix i₀ msg Q).run x = (Q (msg (x i₀))).run x := by
  rw [NIHProtocol.run_eq, NIHProtocol.run_eq]
  have hpref : prefixTranscript (Nat.le_add_right b c')
      ((NIHProtocol.bindPrefix i₀ msg Q).transcript x) = msg (x i₀) := by
    funext j
    rw [prefixTranscript_apply, NIHProtocol.transcript_eq,
      NIHProtocol.partialTranscript_bindPrefix]
    simp [j.isLt]
  have hsuf : suffixTranscript le_rfl ((NIHProtocol.bindPrefix i₀ msg Q).transcript x) =
      (Q (msg (x i₀))).transcript x := by
    funext j
    rw [suffixTranscript_apply, NIHProtocol.transcript_eq, NIHProtocol.transcript_eq,
      NIHProtocol.partialTranscript_bindPrefix]
    have hge : ¬ (b + j.1 < b) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hge)]
    exact NIHProtocol.partialTranscript_congr_idx (Q (msg (x i₀))) x (by omega) _ _
      (by dsimp only; omega)
  change (Q (prefixTranscript (Nat.le_add_right b c')
      ((NIHProtocol.bindPrefix i₀ msg Q).transcript x))).out
    (suffixTranscript le_rfl ((NIHProtocol.bindPrefix i₀ msg Q).transcript x)) = _
  rw [hpref, hsuf]

/-- Prefix broadcast followed by a conditional NOF subprotocol: player `i₀` broadcasts `b` bits
`msg ((x_j)_{j ≠ i₀})`, and all players subsequently run `Q` indexed by the broadcast message. -/
@[expose]
def NOFProtocol.bindPrefix {b c' : ℕ} (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (Q : (Fin b → Bool) → NOFProtocol X Z c') : NOFProtocol X Z (b + c') where
  speaker t hist :=
    if ht : t.1 < b then i₀
    else (Q (prefixTranscript (Nat.le_of_not_lt ht) hist)).speaker
      ⟨t.1 - b, by omega⟩ (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le hist)
  sendBit t i others hist :=
    if ht : t.1 < b then
      if hi : i = i₀ then msg (fun j hj ↦ others j (hi ▸ hj)) ⟨t.1, ht⟩ else false
    else (Q (prefixTranscript (Nat.le_of_not_lt ht) hist)).sendBit
      ⟨t.1 - b, by omega⟩ i others
      (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le hist)
  out τ := (Q (prefixTranscript (Nat.le_add_right b c') τ)).out (suffixTranscript le_rfl τ)

private lemma NOFProtocol.partialTranscript_bindPrefix {b c' : ℕ} (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (Q : (Fin b → Bool) → NOFProtocol X Z c') (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ) (hm : m ≤ b + c') (i : Fin m),
      (NOFProtocol.bindPrefix i₀ msg Q).partialTranscript x m hm i =
        if hi : i.1 < b then msg (fun u _ ↦ x u) ⟨i.1, hi⟩
        else (Q (msg (fun u _ ↦ x u))).partialTranscript x (m - b) (by omega)
          ⟨i.1 - b, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    -- Step 1: Coordinates `i < m` follow from the inductive hypothesis.
    by_cases him : i.1 < m
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ hm him, ih (Nat.le_of_succ_le hm)]
      split_ifs with hi
      · rfl
      · have hsub : m + 1 - b = (m - b) + 1 := by omega
        have hidx : i.1 - b < (m - b) + 1 := by omega
        rw [NOFProtocol.partialTranscript_congr_idx (Q (msg (fun u _ ↦ x u))) x hsub (by omega)
            (by omega) (i₁ := ⟨i.1 - b, by omega⟩) (i₂ := ⟨i.1 - b, hidx⟩) rfl,
          NOFProtocol.partialTranscript_succ_lt _ _ _ (by omega) (by dsimp only; omega)]
    -- Step 2: Coordinate `i = m` splits into prefix broadcast (`m < b`) vs continuation (`b ≤ m`).
    · have him_eq : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt him)
      subst him_eq
      rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq]
      by_cases hmb : m < b
      · have hsp : ∀ hist, (NOFProtocol.bindPrefix i₀ msg Q).speaker ⟨m, hm⟩ hist = i₀ := by
          intro hist
          change (if ht : m < b then i₀ else _) = i₀
          exact dite_eq_left_of_eq_true (eq_true hmb)
        rw [hsp]
        change (if ht : m < b then
            if _hi : i₀ = i₀ then msg (fun j _ ↦ x j) ⟨m, ht⟩ else false
          else _) = if hi : m < b then msg (fun u _ ↦ x u) ⟨m, hi⟩ else _
        rw [dite_eq_left_of_eq_true (eq_true hmb), dite_eq_left_of_eq_true (eq_true rfl),
          dite_eq_left_of_eq_true (eq_true hmb)]
      · have hpref : prefixTranscript (Nat.le_of_not_lt hmb)
            ((NOFProtocol.bindPrefix i₀ msg Q).partialTranscript x m (Nat.le_of_succ_le hm)) =
            msg (fun u _ ↦ x u) := by
          funext u
          rw [prefixTranscript_apply, ih (Nat.le_of_succ_le hm)]
          simp [u.isLt]
        have hsuf : suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt hmb)).le
            ((NOFProtocol.bindPrefix i₀ msg Q).partialTranscript x m (Nat.le_of_succ_le hm)) =
            (Q (msg (fun u _ ↦ x u))).partialTranscript x (m - b) (by omega) := by
          funext u
          rw [suffixTranscript_apply, ih (Nat.le_of_succ_le hm)]
          have hge : ¬ (b + u.1 < b) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hge)]
          exact NOFProtocol.partialTranscript_congr_idx (Q (msg (fun u _ ↦ x u))) x rfl _ _
            (by dsimp only; omega)
        let τm := (NOFProtocol.bindPrefix i₀ msg Q).partialTranscript x m (Nat.le_of_succ_le hm)
        have hsp : (NOFProtocol.bindPrefix i₀ msg Q).speaker ⟨m, hm⟩ τm =
            (Q (msg (fun u _ ↦ x u))).speaker ⟨m - b, by omega⟩
              ((Q (msg (fun u _ ↦ x u))).partialTranscript x (m - b) (by omega)) := by
          change (if ht : m < b then i₀
            else (Q (prefixTranscript (Nat.le_of_not_lt ht) τm)).speaker ⟨m - b, by omega⟩
              (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le τm)) = _
          rw [dite_eq_right_of_eq_false (eq_false hmb), hpref, hsuf]
        rw [hsp]
        let spk := (Q (msg (fun u _ ↦ x u))).speaker ⟨m - b, by omega⟩
          ((Q (msg (fun u _ ↦ x u))).partialTranscript x (m - b) (by omega))
        change (if ht : m < b then _
          else (Q (prefixTranscript (Nat.le_of_not_lt ht) τm)).sendBit ⟨m - b, by omega⟩
            spk (fun j _ ↦ x j)
            (suffixTranscript (Nat.add_sub_of_le (Nat.le_of_not_lt ht)).le τm)) =
          if hi : m < b then _ else _
        rw [dite_eq_right_of_eq_false (eq_false hmb), dite_eq_right_of_eq_false (eq_false hmb),
          hpref, hsuf]
        have hsub : m + 1 - b = (m - b) + 1 := by omega
        rw [NOFProtocol.partialTranscript_congr_idx (Q (msg (fun u _ ↦ x u))) x hsub (by omega)
          (by omega) (i₁ := ⟨m - b, by omega⟩) (i₂ := ⟨m - b, Nat.lt_succ_self (m - b)⟩) rfl,
          NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq]

/-- Evaluation formula for `NOFProtocol.bindPrefix`: running the composite protocol matches
running `Q (msg ((x_j)_{j ≠ i₀}))`. -/
@[grind =] lemma NOFProtocol.run_bindPrefix {b c' : ℕ} (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (Q : (Fin b → Bool) → NOFProtocol X Z c') (x : ∀ j : Fin k, X j) :
    (NOFProtocol.bindPrefix i₀ msg Q).run x = (Q (msg (fun u _ ↦ x u))).run x := by
  rw [NOFProtocol.run_eq, NOFProtocol.run_eq]
  have hpref : prefixTranscript (Nat.le_add_right b c')
      ((NOFProtocol.bindPrefix i₀ msg Q).transcript x) = msg (fun u _ ↦ x u) := by
    funext j
    rw [prefixTranscript_apply, NOFProtocol.transcript_eq,
      NOFProtocol.partialTranscript_bindPrefix]
    simp [j.isLt]
  have hsuf : suffixTranscript le_rfl ((NOFProtocol.bindPrefix i₀ msg Q).transcript x) =
      (Q (msg (fun u _ ↦ x u))).transcript x := by
    funext j
    rw [suffixTranscript_apply, NOFProtocol.transcript_eq, NOFProtocol.transcript_eq,
      NOFProtocol.partialTranscript_bindPrefix]
    have hge : ¬ (b + j.1 < b) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hge)]
    exact NOFProtocol.partialTranscript_congr_idx (Q (msg (fun u _ ↦ x u))) x (by omega) _ _
      (by dsimp only; omega)
  change (Q (prefixTranscript (Nat.le_add_right b c')
      ((NOFProtocol.bindPrefix i₀ msg Q).transcript x))).out
    (suffixTranscript le_rfl ((NOFProtocol.bindPrefix i₀ msg Q).transcript x)) = _
  rw [hpref, hsuf]

private lemma NIHProtocol.partialTranscript_mono_idx {c : ℕ} (P : NIHProtocol X Z c)
    (x : ∀ j : Fin k, X j) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ (h₁ : m₁ ≤ c) (h₂ : m₂ ≤ c)
      (i₁ : Fin m₁) (i₂ : Fin m₂), i₁.1 = i₂.1 →
      P.partialTranscript x m₁ h₁ i₁ = P.partialTranscript x m₂ h₂ i₂ := by
  intro m₁ m₂ hm₁₂ h₁ h₂
  induction m₂ with
  | zero =>
    intro i₁ _ _
    have hm0 : m₁ = 0 := Nat.eq_zero_of_le_zero hm₁₂
    subst hm0
    exact Fin.elim0 i₁
  | succ m₂ ih =>
    intro i₁ i₂ hi
    rcases eq_or_lt_of_le hm₁₂ with rfl | hlt
    · exact NIHProtocol.partialTranscript_congr_idx P x rfl h₁ h₂ hi
    · have hi₂ : i₂.1 < m₂ := by
        have := i₁.isLt
        omega
      rw [NIHProtocol.partialTranscript_succ_lt _ _ _ h₂ hi₂]
      exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h₂) i₁ ⟨i₂.1, hi₂⟩ hi

/-- Appending `k` local check bits `check i (x i)` to a Boolean NIH protocol `P` of cost `c`
yields a `(c + k)`-bit NIH protocol computing `P.run x && decide (∀ i, check i (x i) = true)`. -/
@[expose]
def NIHProtocol.seqChecks {c : ℕ} (P : NIHProtocol X Bool c) (check : ∀ i : Fin k, X i → Bool) :
    NIHProtocol X Bool (c + k) where
  speaker t hist :=
    if ht : t.1 < c then P.speaker ⟨t.1, ht⟩ hist
    else ⟨t.1 - c, by omega⟩
  sendBit t i xi hist :=
    if ht : t.1 < c then P.sendBit ⟨t.1, ht⟩ i xi hist
    else check i xi
  out τ :=
    P.out (prefixTranscript (Nat.le_add_right c k) τ) &&
      decide (∀ i : Fin k, τ ⟨c + i.1, by omega⟩ = true)

private lemma NIHProtocol.partialTranscript_seqChecks {c : ℕ} (P : NIHProtocol X Bool c)
    (check : ∀ i : Fin k, X i → Bool) (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ) (hm : m ≤ c + k) (i : Fin m),
      (P.seqChecks check).partialTranscript x m hm i =
        if hi : i.1 < c then P.partialTranscript x c le_rfl ⟨i.1, hi⟩
        else check ⟨i.1 - c, by omega⟩ (x ⟨i.1 - c, by omega⟩) := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    -- Step 1: Coordinates `i < m` follow from the inductive hypothesis.
    by_cases him : i.1 < m
    · rw [NIHProtocol.partialTranscript_succ_lt _ _ _ hm him, ih (Nat.le_of_succ_le hm)]
    -- Step 2: Coordinate `i = m` splits into `P` round (`m < c`) vs appended check (`c ≤ m`).
    · have him_eq : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt him)
      subst him_eq
      rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq]
      let τm := (P.seqChecks check).partialTranscript x m (Nat.le_of_succ_le hm)
      by_cases hmc : m < c
      · have hprev : τm = P.partialTranscript x m (Nat.le_of_lt hmc) := by
          funext j
          dsimp only [τm]
          rw [ih (Nat.le_of_succ_le hm), dite_eq_left_of_eq_true (eq_true (lt_trans j.isLt hmc))]
          exact (NIHProtocol.partialTranscript_mono_idx P x (Nat.le_of_lt hmc)
            (Nat.le_of_lt hmc) le_rfl j ⟨j.1, lt_trans j.isLt hmc⟩ rfl).symm
        have hsp : (P.seqChecks check).speaker ⟨m, hm⟩ τm =
            P.speaker ⟨m, hmc⟩ (P.partialTranscript x m (Nat.le_of_lt hmc)) := by
          change (if ht : m < c then P.speaker ⟨m, ht⟩ τm else _) = _
          rw [dite_eq_left_of_eq_true (eq_true hmc), hprev]
        rw [hsp]
        let spk := P.speaker ⟨m, hmc⟩ (P.partialTranscript x m (Nat.le_of_lt hmc))
        have hsend : (P.seqChecks check).sendBit ⟨m, hm⟩ spk (x spk) τm =
            P.partialTranscript x c le_rfl ⟨m, hmc⟩ := by
          change (if ht : m < c then P.sendBit ⟨m, ht⟩ spk (x spk) τm else _) = _
          rw [dite_eq_left_of_eq_true (eq_true hmc), hprev]
          have hstep' : P.sendBit ⟨m, hmc⟩ spk (x spk)
              (P.partialTranscript x m (Nat.le_of_lt hmc)) =
              P.partialTranscript x (m + 1) hmc ⟨m, Nat.lt_succ_self m⟩ := by
            rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq]
          exact hstep'.trans (NIHProtocol.partialTranscript_mono_idx P x hmc hmc le_rfl
            ⟨m, Nat.lt_succ_self m⟩ ⟨m, hmc⟩ rfl)
        rw [hsend, dite_eq_left_of_eq_true (eq_true hmc)]
      · have hsp : (P.seqChecks check).speaker ⟨m, hm⟩ τm = ⟨m - c, by omega⟩ := by
          change (if ht : m < c then P.speaker ⟨m, ht⟩ τm else ⟨m - c, by omega⟩) = _
          exact dite_eq_right_of_eq_false (eq_false hmc)
        rw [hsp]
        change (if ht : m < c then _ else check ⟨m - c, by omega⟩ (x ⟨m - c, by omega⟩)) =
          if hi : m < c then _ else _
        rw [dite_eq_right_of_eq_false (eq_false hmc), dite_eq_right_of_eq_false (eq_false hmc)]

/-- Evaluation formula for `NIHProtocol.seqChecks`. -/
@[simp, grind =] lemma NIHProtocol.run_seqChecks {c : ℕ} (P : NIHProtocol X Bool c)
    (check : ∀ i : Fin k, X i → Bool) (x : ∀ j : Fin k, X j) :
    (P.seqChecks check).run x = (P.run x && decide (∀ i : Fin k, check i (x i) = true)) := by
  rw [NIHProtocol.run_eq, NIHProtocol.run_eq]
  have hpref : prefixTranscript (Nat.le_add_right c k) ((P.seqChecks check).transcript x) =
      P.transcript x := by
    funext j
    rw [prefixTranscript_apply, NIHProtocol.transcript_eq,
      NIHProtocol.partialTranscript_seqChecks, dite_eq_left_of_eq_true (eq_true j.isLt)]
    rfl
  have hsuf : (∀ i : Fin k, (P.seqChecks check).transcript x ⟨c + i.1, by omega⟩ = true) ↔
      (∀ i : Fin k, check i (x i) = true) := by
    refine forall_congr' fun i ↦ ?_
    rw [NIHProtocol.transcript_eq, NIHProtocol.partialTranscript_seqChecks]
    have hge : ¬ (c + i.1 < c) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hge)]
    have hidx : (⟨c + i.1 - c, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
  change (P.out (prefixTranscript (Nat.le_add_right c k) ((P.seqChecks check).transcript x)) &&
      decide (∀ i : Fin k, (P.seqChecks check).transcript x ⟨c + i.1, by omega⟩ = true)) = _
  rw [hpref, decide_eq_decide.mpr hsuf]

end SequentialCombinators

/-! ### 3. Broadcast-and-Verify Equality and Check Combinators -/

section BroadcastCombinators

variable {k : ℕ} {X : Fin k → Type*}

/-- Indexing map enumerating the `k - 1` players distinct from `i₀` whenever `0 < k`. -/
@[expose]
def otherPlayer (hk : 0 < k) (i₀ : Fin k) (r : Fin (k - 1)) : Fin k :=
  if r.1 < i₀.1 then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩

/-- Every value `otherPlayer hk i₀ r` differs from `i₀`. -/
lemma otherPlayer_ne (hk : 0 < k) (i₀ : Fin k) (r : Fin (k - 1)) :
    otherPlayer hk i₀ r ≠ i₀ := by
  intro h
  have hval := congrArg Fin.val h
  have := r.isLt
  have := i₀.isLt
  dsimp only [otherPlayer] at hval
  split_ifs at hval <;> dsimp only at hval <;> omega

/-- Every player `i ≠ i₀` lies in the range of `otherPlayer hk i₀`. -/
lemma exists_otherPlayer_eq (hk : 0 < k) (i₀ : Fin k) {i : Fin k} (hi : i ≠ i₀) :
    ∃ r : Fin (k - 1), otherPlayer hk i₀ r = i := by
  have hne : i.1 ≠ i₀.1 := fun h ↦ hi (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    dsimp only [otherPlayer]
    simp [hlt]
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    dsimp only [otherPlayer]
    have hnot : ¬ (i.1 - 1 < i₀.1) := by omega
    simp [hnot]
    omega

private lemma NIHProtocol.partialTranscript_constHist {c : ℕ}
    (sp : Fin c → Fin k) (f : ∀ i : Fin k, X i → Bool)
    (out : (Fin c → Bool) → Bool) (x : ∀ j : Fin k, X j) :
    ∀ (r : ℕ) (hr : r ≤ c) (j : Fin r),
      ({ speaker := fun t _ ↦ sp t
         sendBit := fun _ i xi _ ↦ f i xi
         out := out } : NIHProtocol X Bool c).partialTranscript x r hr j =
        f (sp ⟨j.1, lt_of_lt_of_le j.2 hr⟩)
          (x (sp ⟨j.1, lt_of_lt_of_le j.2 hr⟩)) := by
  intro r hr
  induction r with
  | zero => intro j; exact Fin.elim0 j
  | succ r ih =>
    intro j
    by_cases hj : j.1 < r
    · rw [NIHProtocol.partialTranscript_succ_lt _ _ _ hr hj]
      exact ih (Nat.le_of_succ_le hr) ⟨j.1, hj⟩
    · have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
      subst hjr
      rw [NIHProtocol.partialTranscript_succ_self, NIHProtocol.stepBit_eq]

private lemma NOFProtocol.partialTranscript_constHist {c : ℕ}
    (sp : Fin c → Fin k)
    (f : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → Bool)
    (out : (Fin c → Bool) → Bool) (x : ∀ j : Fin k, X j) :
    ∀ (r : ℕ) (hr : r ≤ c) (j : Fin r),
      ({ speaker := fun t _ ↦ sp t
         sendBit := fun _ i others _ ↦ f i others
         out := out } : NOFProtocol X Bool c).partialTranscript x r hr j =
        f (sp ⟨j.1, lt_of_lt_of_le j.2 hr⟩) (fun u _ ↦ x u) := by
  intro r hr
  induction r with
  | zero => intro j; exact Fin.elim0 j
  | succ r ih =>
    intro j
    by_cases hj : j.1 < r
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ hr hj]
      exact ih (Nat.le_of_succ_le hr) ⟨j.1, hj⟩
    · have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
      subst hjr
      rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq]

/-- Standard `b + k` bit NIH equality protocol given an injective `b`-bit encoding `enc` of `α`.
Player `0` broadcasts `enc (x 0)`, and each player `i : Fin k` broadcasts
`decide (enc (x i) = enc (x 0))`. -/
@[expose]
def NIHProtocol.broadcastEq {α : Type*} {b : ℕ} (hk : 0 < k) (enc : α → Fin b → Bool) :
    NIHProtocol (fun _ : Fin k ↦ α) Bool (b + k) :=
  NIHProtocol.bindPrefix ⟨0, hk⟩ enc fun m ↦
    { speaker := fun i _ ↦ i
      sendBit := fun _ _ xi _ ↦ decide (enc xi = m)
      out := fun τ ↦ decide (∀ i : Fin k, τ i = true) }

/-- Correctness of `NIHProtocol.broadcastEq` whenever `enc` is injective. -/
theorem NIHProtocol.computes_broadcastEq {α : Type*} [DecidableEq α] {b : ℕ} (hk : 0 < k)
    {enc : α → Fin b → Bool} (henc : Function.Injective enc) :
    (NIHProtocol.broadcastEq (k := k) hk enc).Computes
      (fun x ↦ decide (∀ i j : Fin k, x i = x j)) := by
  intro x
  rw [NIHProtocol.broadcastEq, NIHProtocol.run_bindPrefix]
  simp only [NIHProtocol.run_eq, NIHProtocol.transcript_eq]
  simp_rw [NIHProtocol.partialTranscript_constHist (X := fun _ : Fin k ↦ α) (fun i ↦ i)
    (fun _ xi ↦ decide (enc xi = enc (x ⟨0, hk⟩))) (fun τ ↦ decide (∀ i : Fin k, τ i = true))
    x k le_rfl]
  simp only [decide_eq_true_eq]
  rw [decide_eq_decide]
  constructor
  · intro h i j
    exact (henc (h i)).trans (henc (h j)).symm
  · intro h i
    exact congrArg enc (h i ⟨0, hk⟩)

/-- Broadcast-and-verify NOF protocol: player `i₀` broadcasts `msg ((x_j)_{j ≠ i₀})` of length `b`,
and each player `i : Fin k` broadcasts `1` bit `check i ((x_j)_{j ≠ i}) m`; the output is `true`
iff every check bit is `true`. -/
@[expose]
def NOFProtocol.broadcastAndVerify {b : ℕ} (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (check : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin b → Bool) → Bool) :
    NOFProtocol X Bool (b + k) :=
  NOFProtocol.bindPrefix i₀ msg fun m ↦
    { speaker := fun i _ ↦ i
      sendBit := fun _ i others _ ↦ check i others m
      out := fun τ ↦ decide (∀ i : Fin k, τ i = true) }

/-- Evaluation formula for `NOFProtocol.broadcastAndVerify`. -/
@[grind =] lemma NOFProtocol.run_broadcastAndVerify {b : ℕ} (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (check : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin b → Bool) → Bool)
    (x : ∀ j : Fin k, X j) :
    (NOFProtocol.broadcastAndVerify i₀ msg check).run x =
      decide (∀ i : Fin k, check i (fun j _ ↦ x j) (msg (fun j _ ↦ x j)) = true) := by
  rw [NOFProtocol.broadcastAndVerify, NOFProtocol.run_bindPrefix, NOFProtocol.run_eq,
    NOFProtocol.transcript_eq]
  simp_rw [NOFProtocol.partialTranscript_constHist (fun i ↦ i)
    (fun i others ↦ check i others (msg (fun u _ ↦ x u)))
    (fun τ ↦ decide (∀ i : Fin k, τ i = true)) x k le_rfl]

/-- Broadcast-and-verify NIH protocol where player `i₀` broadcasts `msg (x i₀)` of length `b` and
each of the remaining `k - 1` players `i ≠ i₀` broadcasts `1` verification bit `check i (x i) m`. -/
@[expose]
def NIHProtocol.broadcastVerifyOthers {b : ℕ} (hk : 0 < k) (i₀ : Fin k)
    (msg : X i₀ → Fin b → Bool) (check : ∀ i : Fin k, X i → (Fin b → Bool) → Bool) :
    NIHProtocol X Bool (b + (k - 1)) :=
  NIHProtocol.bindPrefix i₀ msg fun m ↦
    { speaker := fun r _ ↦ otherPlayer hk i₀ r
      sendBit := fun _ i xi _ ↦ check i xi m
      out := fun τ ↦ decide (∀ r : Fin (k - 1), τ r = true) }

/-- Evaluation formula for `NIHProtocol.broadcastVerifyOthers`. -/
@[simp, grind =] lemma NIHProtocol.run_broadcastVerifyOthers {b : ℕ} (hk : 0 < k) (i₀ : Fin k)
    (msg : X i₀ → Fin b → Bool) (check : ∀ i : Fin k, X i → (Fin b → Bool) → Bool)
    (x : ∀ j : Fin k, X j) :
    (NIHProtocol.broadcastVerifyOthers hk i₀ msg check).run x =
      decide (∀ i : Fin k, i ≠ i₀ → check i (x i) (msg (x i₀)) = true) := by
  rw [NIHProtocol.broadcastVerifyOthers, NIHProtocol.run_bindPrefix, NIHProtocol.run_eq,
    NIHProtocol.transcript_eq]
  simp_rw [NIHProtocol.partialTranscript_constHist (otherPlayer hk i₀)
    (fun i xi ↦ check i xi (msg (x i₀)))
    (fun τ ↦ decide (∀ r : Fin (k - 1), τ r = true)) x (k - 1) le_rfl]
  rw [decide_eq_decide]
  constructor
  · intro h i hi
    obtain ⟨r, rfl⟩ := exists_otherPlayer_eq hk i₀ hi
    exact h r
  · intro h r
    exact h (otherPlayer hk i₀ r) (otherPlayer_ne hk i₀ r)

/-- Broadcast-and-verify NOF protocol where player `i₀` broadcasts `msg ((x_j)_{j ≠ i₀})` of length
`b` and each of the remaining `k - 1` players `i ≠ i₀` broadcasts `1` verification bit
`check i ((x_j)_{j ≠ i}) m`. -/
@[expose]
def NOFProtocol.broadcastVerifyOthers {b : ℕ} (hk : 0 < k) (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (check : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin b → Bool) → Bool) :
    NOFProtocol X Bool (b + (k - 1)) :=
  NOFProtocol.bindPrefix i₀ msg fun m ↦
    { speaker := fun r _ ↦ otherPlayer hk i₀ r
      sendBit := fun _ i others _ ↦ check i others m
      out := fun τ ↦ decide (∀ r : Fin (k - 1), τ r = true) }

/-- Evaluation formula for `NOFProtocol.broadcastVerifyOthers`. -/
@[grind =] lemma NOFProtocol.run_broadcastVerifyOthers {b : ℕ} (hk : 0 < k) (i₀ : Fin k)
    (msg : (∀ j : Fin k, j ≠ i₀ → X j) → Fin b → Bool)
    (check : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin b → Bool) → Bool)
    (x : ∀ j : Fin k, X j) :
    (NOFProtocol.broadcastVerifyOthers hk i₀ msg check).run x =
      decide (∀ i : Fin k, i ≠ i₀ →
        check i (fun j _ ↦ x j) (msg (fun j _ ↦ x j)) = true) := by
  rw [NOFProtocol.broadcastVerifyOthers, NOFProtocol.run_bindPrefix, NOFProtocol.run_eq,
    NOFProtocol.transcript_eq]
  simp_rw [NOFProtocol.partialTranscript_constHist (otherPlayer hk i₀)
    (fun i others ↦ check i others (msg (fun u _ ↦ x u)))
    (fun τ ↦ decide (∀ r : Fin (k - 1), τ r = true)) x (k - 1) le_rfl]
  rw [decide_eq_decide]
  constructor
  · intro h i hi
    obtain ⟨r, rfl⟩ := exists_otherPlayer_eq hk i₀ hi
    exact h r
  · intro h r
    exact h (otherPlayer hk i₀ r) (otherPlayer_ne hk i₀ r)

end BroadcastCombinators

end CommunicationComplexity
